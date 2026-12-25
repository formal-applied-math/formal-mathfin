/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module
-- Exe tooling that loads the built library at run time, like `MathFinLibTools/Blueprint.lean`. It
-- imports no MathFinLib module at compile time, so building it compiles only core Lean and Batteries.
-- Batteries' linter API is `meta`, so the file is a meta section; each import is both plain (its
-- initializers run in the executable) and `meta` (the meta code may call it), as in `Blueprint.lean`.

public import Lean
public meta import Lean
public import Batteries.Tactic.Lint.Basic
public meta import Batteries.Tactic.Lint.Basic

/-!
# `mathfinlib_index` — the environment's account of every MathFinLib declaration

Loads the environment of the umbrella `MathFinLib` and writes one JSON record per declaration made
in a `MathFinLib.*` module (auto-generated and internal declarations excluded): its kind, module and
line, privacy, docstring, statement (pretty-printed, and the hash of its `Expr`, which does not
depend on binder names), the library declarations it uses, the subset in its statement, whether it mentions any
MathFinLib constant, and its core attributes (`simp`, `instance`).

`tools/verify/decl_index.py` reads the file; `find`, `decl_diff` and the ratchet's index metrics
are built on it (`docs/specs/2026-11-05-library-practices-design.md` §2).

Uses look through the compiler's auxiliary constants (`foo._proof_1`, `foo.match_1`, …): an edge
`a → b` means `b` occurs in `a`'s statement or value, directly or inside an auxiliary constant
that `a` refers to. The blueprint also tags a few objects defined upstream, such as Mathlib's Brownian
motion; `upstream_uses` lists those that `a` refers to, so that a result about one of them is placed on
the map (`tools/verify/program_tree.py`).

Run on the runner after `lake build` (the load is the same as `lake lint`'s), or locally with
the daemon down:

  `lake exe mathfinlib_index decl-index.json`
  `lake exe mathfinlib_index frontier-index.json 1 MathFinLibFrontier`
  `lake exe mathfinlib_index examples-index.json 1 MathFinLibExamples`

The optional third argument selects the root. The examples index also reports the constants in
declaration values, excluding type expressions, and the axioms Lean collects for each declaration.
The gate follows value dependencies through local helpers to check the worked proofs. The
connector library `MathFinLibFrontier` (stated, unproved bridges; never imported by `MathFinLib`) is
indexed on its own, so its statements can be placed against the library's without entering the
library's own index.
-/

public meta section

open Lean Meta

namespace MathFinLibTools.Index

/-- The aggregators restate the library (`#guard_msgs` pins, blueprint tags) and declare
nothing of their own worth indexing. -/
def aggregators : List Name := [`MathFinLib.AxiomAudit, `MathFinLib.AxiomAuditGen, `MathFinLib.Blueprint]

/-- The module that declares `n`, if it is imported. -/
def moduleOf (env : Environment) (n : Name) : Option Name := do
  let idx ← env.getModuleIdxFor? n
  env.header.moduleNames[idx]?

/-- Declared in a library module (aggregators included: their auxiliary constants are still
library constants, only not indexed). The connector library counts as library too, so a
connector's uses resolve to the MathFinLib declarations it states things about. -/
def inLibrary (env : Environment) (n : Name) : Bool :=
  match moduleOf env n with
  | some m => (`MathFinLib).isPrefixOf m || (`MathFinLibFrontier).isPrefixOf m ||
      (`MathFinLibExamples).isPrefixOf m
  | none => false

/-- The declaration a reader would name: not compiler-generated, not a constructor or recursor,
declared in a non-aggregator module under `root`. A private name is judged by its user-facing
part. -/
def indexed (root : Name) (env : Environment) (n : Name) (ci : ConstantInfo) : Bool :=
  inLibrary env n && root.isPrefixOf ((moduleOf env n).getD .anonymous) &&
    !(aggregators.contains ((moduleOf env n).getD .anonymous)) &&
    !(ci matches .ctorInfo _ | .recInfo _ | .quotInfo _) &&
    !env.isAutoDecl (privateToUserName n) &&
    -- `deriving DecidableEq` on an enumeration adds this theorem
    !(n matches .str _ "ofNat_ctorIdx")

def kindOf (env : Environment) (n : Name) : ConstantInfo → String
  | .thmInfo _ => "theorem"
  | .defnInfo _ => if isInstanceCore env n then "instance" else "def"
  | .opaqueInfo _ => "opaque"
  | .axiomInfo _ => "axiom"
  | .inductInfo _ => if isStructure env n then "structure" else "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"
  | .quotInfo _ => "quot"

/-- Follow the given edges through auxiliary constants until reaching indexed declarations. -/
def indexedUses {m : Type → Type} [Monad m] (isIndexed : Name → Bool) (self : Name) (seeds : Array Name)
    (auxiliaryUses : Name → m (Array Name)) : m NameSet := do
  let mut out : NameSet := {}
  let mut seen : NameSet := {}
  let mut stack := seeds
  while !stack.isEmpty do
    let c := stack.back!
    stack := stack.pop
    if seen.contains c then continue
    seen := seen.insert c
    if isIndexed c then
      if c != self then out := out.insert c
    else
      stack := stack ++ (← auxiliaryUses c)
  return out

/-- The indexed declarations `ci` refers to, looking through auxiliary library constants. -/
def usesOf (env : Environment) (isIndexed : Name → Bool) (self : Name) (ci : ConstantInfo) :
    NameSet := Id.run do
  indexedUses isIndexed self ci.getUsedConstantsAsSet.toArray fun c =>
    return if inLibrary env c then
      ((env.find? c).map (·.getUsedConstantsAsSet.toArray)).getD #[]
    else #[]

/-- The constants of other packages that the blueprint tags, read from its export
(`docs/blueprint_nodes.json`); none if there is no export. -/
def upstreamNodes (env : Environment) (path : System.FilePath := "docs/blueprint_nodes.json") :
    IO NameHashSet := do
  unless ← path.pathExists do return {}
  let text ← IO.FS.readFile path
  let nodes ← IO.ofExcept ((Json.parse text).bind (·.getArr?))
  return nodes.foldl (init := {}) fun s node =>
    match node.getObjValAs? String "name" with
    | .ok name =>
      let n := name.toName
      if env.contains n && !inLibrary env n then s.insert n else s
    | .error _ => s

/-- The tagged upstream constants `ci` refers to, looking through auxiliary library constants and
through the constants of the modules that declare the tagged ones: `IsBrownianReal` extends the
tagged `IsPreBrownianReal` in the same module. -/
def upstreamUsesOf (env : Environment) (isIndexed : Name → Bool) (upstream : NameHashSet)
    (self : Name) (ci : ConstantInfo) : Array Name := Id.run do
  if upstream.isEmpty then return #[]
  let modules := upstream.fold (init := ({} : NameHashSet)) fun s n =>
    ((moduleOf env n).map s.insert).getD s
  let found ← indexedUses (fun c => upstream.contains c || isIndexed c) self
    ci.getUsedConstantsAsSet.toArray fun c =>
      return if inLibrary env c || ((moduleOf env c).map modules.contains).getD false then
        ((env.find? c).map (·.getUsedConstantsAsSet.toArray)).getD #[]
      else #[]
  return found.toArray.filter upstream.contains

/-- Constants in a value's term positions. Binder domains, type arguments and local type
annotations can repeat a statement's constants inside the value's expression. Expand let
bindings so a reference whose result is discarded or used only in a type earns no edge. -/
def valueConstants (env : Environment) (ci : ConstantInfo) : MetaM (Array Name) := do
  let some value := ci.value? (allowOpaque := true) | return #[]
  let value ← zetaReduce value
  let (_, names) ← (Meta.forEachExpr' (m := StateRefT NameHashSet MetaM) value fun e => do
    if ← Meta.isType e then
      return false
    if let .const c _ := e then
      if inLibrary env c then
        modify (·.insert c)
    return true).run {}
  return names.toArray

/-- The value dependencies of a client, expanding only auxiliary constants from its own
module. Indexed local helpers have their own value records. -/
def valueUsesOf (env : Environment) (isIndexed : Name → Bool) (self : Name) (ci : ConstantInfo) :
    MetaM NameSet := do
  let mod := moduleOf env self
  indexedUses isIndexed self (← valueConstants env ci) fun c => do
    if moduleOf env c == mod then
      if let some aux := env.find? c then
        return ← valueConstants env aux
    return #[]

/-- The statement on one line, or the raw `Expr` if the delaborator fails. -/
def ppType (t : Expr) : MetaM String := do
  try
    return (← ppExpr t).pretty 100000
  catch _ =>
    return toString t

def record (env : Environment) (simps : SimpTheorems) (isIndexed : Name → Bool)
    (upstream : NameHashSet) (client : Bool) (n : Name) (ci : ConstantInfo) : MetaM Json := do
  let doc ← findDocString? env n
  let line := (← findDeclarationRanges? n).map (·.range.pos.line) |>.getD 0
  let uses := usesOf env isIndexed n ci
  let typeNames := ci.type.getUsedConstants
  let typeUsesLib := typeNames.any (inLibrary env)
  let mut attrs : Array Json := #[]
  if simps.isLemma (.decl n) then attrs := attrs.push "simp"
  if isInstanceCore env n then attrs := attrs.push "instance"
  let extra ← if client then do
    let valueUses ← valueUsesOf env isIndexed n ci
    let axioms ← Lean.collectAxioms n
    pure [("value_uses", toJson (valueUses.toArray.qsort Name.lt)), ("axioms", toJson axioms)]
  else pure []
  return Json.mkObj ([
    ("name", toJson n),
    ("kind", kindOf env n ci),
    ("module", toJson ((moduleOf env n).getD .anonymous)),
    ("line", line),
    ("private", isPrivateName n),
    ("doc", match doc with | some d => Json.str d | none => Json.null),
    ("type", ← ppType ci.type),
    ("type_hash", toString ci.type.hash),
    ("type_uses_mathfin", typeUsesLib),
    ("type_uses", toJson ((typeNames.filter isIndexed).qsort Name.lt)),
    ("uses", toJson (uses.toArray.qsort Name.lt)),
    ("upstream_uses", toJson ((upstreamUsesOf env isIndexed upstream n ci).qsort Name.lt)),
    ("attrs", Json.arr attrs)] ++ extra)

/-- The indexed declarations, sorted. -/
def indexedNames (root : Name) (env : Environment) : Array Name :=
  (env.constants.map₁.fold (init := #[]) fun acc n ci =>
    if indexed root env n ci then acc.push n else acc).qsort Name.lt

/-- The records of one slice of the declarations. -/
def records (names : Array Name) (isIndexed : Name → Bool) (upstream : NameHashSet)
    (client : Bool) : MetaM (Array Json) := do
  let env ← getEnv
  let simps := simpExtension.getState env
  names.filterMapM fun n => do
    let some ci := env.find? n | return none
    return some (← record env simps isIndexed upstream client n ci)

end MathFinLibTools.Index

open MathFinLibTools.Index in
/-- `lake exe mathfinlib_index OUT.json [JOBS] [ROOT]`: pretty-printing the statements is the cost,
so the declarations are split into `JOBS` slices (default 4) elaborated on separate threads over
the same, immutable environment. `ROOT` (default `MathFinLib`) is the module loaded and indexed. -/
unsafe def main (args : List String) : IO UInt32 := do
  let some outPath := args.head?
    | IO.eprintln "usage: lake exe mathfinlib_index OUT.json [JOBS] [ROOT]"; return 2
  let jobs := max 1 ((args[1]?.bind String.toNat?).getD 4)
  let root := (args[2]?.map String.toName).getD `MathFinLib
  initSearchPath (← findSysroot)
  Lean.enableInitializersExecution
  let env ← importModules #[{ module := root }] {} (trustLevel := 1024) (loadExts := true)
  let ctx : Core.Context := {
    fileName := "<mathfinlib_index>", fileMap := default, maxHeartbeats := 0,
    options := ({} : Options).setBool `pp.universes false }
  let names := indexedNames root env
  let set : NameHashSet := names.foldl (·.insert ·) {}
  -- Resolve uses of library declarations in a client without re-exporting their records.
  let set := if root == `MathFinLibFrontier || root == `MathFinLibExamples then
    (indexedNames `MathFinLib env).foldl (·.insert ·) set
  else set
  let upstream ← upstreamNodes env
  let size := (names.size + jobs - 1) / jobs
  let tasks ← (List.range jobs).toArray.mapM fun j =>
    IO.asTask (prio := .dedicated) do
      let slice := names.extract (j * size) ((j + 1) * size)
      return (←
        ((records slice set.contains upstream (root == `MathFinLibExamples)).run' {} {}).toIO
          ctx { env }).1
  let mut out : Array Json := #[]
  for t in tasks do
    out := out ++ (← IO.ofExcept (← IO.wait t))
  let revision ← IO.getEnv "MATHFINLIB_INDEX_REVISION"
  let provenance := revision.toList.map fun rev => ("revision", toJson rev)
  let json := Json.mkObj ([("toolchain", toJson Lean.versionString), ("decls", Json.arr out)] ++ provenance)
  IO.FS.writeFile outPath (json.compress ++ "\n")
  return 0
