/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module
-- Exe tooling run with `lean --run`, like `MathFinLibTools/Index.lean`.

public import Lean
public meta import Lean

/-!
# The axioms behind a set of compiled modules, and the code they would run

`#print axioms` answers inside the file it is asked in, where that file's own syntax applies. This
program reads the compiled modules as data and runs none of their code. It walks every constant they
declare, private ones included, and fails if one rests on anything but the three standard axioms.

A module can also register an initializer, a tactic, a macro or a simproc, which then runs in every
file that imports it. The program fails if a module registers more of these than its earlier version.

  `lean --run Axioms.lean BASE MathFinLib.A --bare MathFinLib -- MathFinLib.some_theorem`

`BASE` is the folder with the earlier compiled files. A module after `--bare` must declare nothing. The
names after `--` must be declared in the given modules. Each gets the report `#print axioms` writes.
-/

public meta section

open Lean

/-- Packages at their pins. Their proofs are not opened again, but an axiom named directly is seen. -/
def settled : List Name := [`Init, `Std, `Lean, `Lake, `Batteries, `Mathlib, `Aesop, `Qq, `ProofWidgets,
  `Plausible, `ImportGraph, `LeanSearchClient]

def standard : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- The extensions through which an imported module runs code of its own. `local notation` leaves
entries in the parser extension alone, so that one is free and its macros are not. -/
def running : List Name := [`Lean.regularInitAttr, `Lean.builtinInitAttr, `Lean.Elab.macroAttribute,
  `Lean.Elab.Term.termElabAttribute, `Lean.Elab.Command.commandElabAttribute,
  `Lean.Elab.Tactic.tacticElabAttribute, `Lean.Elab.Term.Quotation.precheckAttribute,
  `Lean.Elab.Tactic.Try.trySuggestionExtension, `Lean.Meta.Simp.simprocExtension,
  `Lean.Meta.Simp.simprocDeclExt, `Lean.PrettyPrinter.Delaborator.delabAttribute,
  `Lean.PrettyPrinter.Delaborator.appUnexpanderAttribute, `Lean.PrettyPrinter.formatterAttribute,
  `Lean.PrettyPrinter.parenthesizerAttribute, `Lean.PrettyPrinter.mkCombinatorFormatterAttribute,
  `Lean.PrettyPrinter.mkCombinatorParenthesizerAttribute, `Lean.attributeExtension,
  `Lean.Linter.unusedVariablesIgnoreFnsExt, `Lean.CodeAction.cmdCodeActionExt,
  `Lean.CodeAction.holeCodeActionExt, `Lean.Server.codeActionProviderExt, `Lean.Server.userRpcProcedures,
  `Lean.Widget.moduleRegistry, `Lean.Doc.docCodeBlockExt, `Lean.Doc.docRoleExt,
  `Lean.Compiler.CSimp.ext, `Lean.externAttr, `Batteries.Tactic.Lint.batteriesLinterExt,
  `Batteries.CodeAction.tacticCodeActionExt, `Batteries.CodeAction.tacticSeqCodeActionExt,
  `Mathlib.Meta.NormNum.normNumExt, `Mathlib.Meta.Positivity.positivityExt,
  `Mathlib.Tactic.Hint.hintExtension, `Mathlib.TacticAnalysis.tacticAnalysisExt,
  `Mathlib.Tactic.Echelon.bareissExt, `Mathlib.Tactic.Basify.opExt, `Mathlib.Tactic.Basify.elimExt]

/-- What a compiled module registers with these, by extension. Nothing if there is no such file. -/
def registered (olean : System.FilePath) : IO (NameMap Nat) := do
  let parts ← #[olean, olean.addExtension "server", olean.addExtension "private"].filterM (·.pathExists)
  if parts.isEmpty then return {}
  let mut out : NameMap Nat := {}
  for (data, _) in ← readModuleDataParts parts do
    for (ext, entries) in data.entries do
      let ext := privateToUserName ext
      if running.contains ext then
        out := out.insert ext (max entries.size (out.getD ext 0))
  return out

def moduleOf (env : Environment) (n : Name) : Name :=
  ((env.getModuleIdxFor? n).bind fun i ↦ env.header.moduleNames[i.toNat]?).getD .anonymous

/-- The axioms `root` reaches, and the constants seen so far. `deep` opens the pinned packages too. -/
def axiomsOf (env : Environment) (deep : Bool) (root : Name) (seen : NameSet) :
    Array Name × NameSet := Id.run do
  let mut seen := seen
  let mut found := #[]
  let mut stack := #[root]
  while !stack.isEmpty do
    let c := stack.back!
    stack := stack.pop
    if seen.contains c then continue
    seen := seen.insert c
    let some info := env.find? c | found := found.push c; continue
    if info matches .axiomInfo _ then found := found.push c
    if deep || !settled.contains (moduleOf env c).getRoot then
      stack := stack ++ info.getUsedConstantsAsSet.toArray
  return (found, seen)

def main (args : List String) : IO UInt32 := do
  let (given, names) := args.span (· != "--")
  let (proved, bare) := (given.drop 1).span (· != "--bare")
  let bare := (bare.drop 1).map String.toName
  let modules := proved.map String.toName ++ bare
  let base : System.FilePath := given.headD ""
  initSearchPath (← findSysroot)
  -- No extension is loaded and no initializer runs, so the modules stay data.
  let env ← importModules (modules.toArray.map fun m ↦ { module := m }) {}
  let mut bad := false
  let mut seen : NameSet := {}
  let mut count := 0
  for m in modules do
    let earlier ← registered (modToFilePath base m "olean")
    for (ext, n) in ← registered (← findOLean m) do
      if n > earlier.getD ext 0 then
        IO.println s!"{m} runs code of its own in every file that imports it ({ext})"
        bad := true
  for (c, _) in env.constants.map₁.toList do
    unless modules.contains (moduleOf env c) do continue
    count := count + 1
    if bare.contains (moduleOf env c) then
      IO.println s!"{privateToUserName c} is declared in {moduleOf env c}, which may only collect records"
      bad := true
    let (found, seen') := axiomsOf env false c seen
    seen := seen'
    for a in found do
      unless standard.contains a do
        IO.println s!"{privateToUserName c} rests on {a}, which is no standard axiom"
        bad := true
  for n in (names.drop 1).map String.toName do
    unless modules.contains (moduleOf env n) do
      IO.println s!"{n} is not declared in the checked modules"
      bad := true
      continue
    let (found, _) := axiomsOf env true n {}
    if found.isEmpty then
      IO.println s!"'{n}' does not depend on any axioms"
    else
      let list := ", ".intercalate ((found.qsort Name.lt).map toString).toList
      IO.println s!"'{n}' depends on axioms: [{list}]"
    bad := bad || found.any (!standard.contains ·)
  if count == 0 then
    IO.println "No constants found in these modules"
    return 1
  IO.println s!"{count} constants checked for axioms"
  return if bad then 1 else 0
