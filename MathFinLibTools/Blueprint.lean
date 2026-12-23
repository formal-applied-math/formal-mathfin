/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module
-- Exe tooling, not library API (a module because the Palomar intake requires every `.lean` file to
-- be one). LeanArchitect declares everything in a `public meta section`, so `main` is `meta` too.
-- Each import is both plain and `meta`: the `meta` one lets `main` call the package, the plain one
-- links its initializers into the executable (a `meta import` alone leaves the environment
-- extensions unregistered at run time, and the exe segfaults).

public import Architect
public meta import Architect

/-!
# `blueprint_export` — blueprint JSON with *inferred* dependency edges

LeanArchitect's own `--json` facet serializes nodes without running
`Node.inferUses` — only its LaTeX path carries `\uses{…}` — so the JSON has
empty edge sets (upstream gap as of `v4.30.0-rc2`). This exe closes the gap by
consuming the package's public API: enumerate the module's blueprint nodes
(`getBlueprintContents`), run the transitive proof-term dependency inference
(a `collectAxioms`-style walk that stops at blueprint-tagged constants — so edges
pass *through* untagged intermediates), and emit one JSON array that
`tools/blueprint_render.py` turns into the mermaid spine of `docs/blueprint.md`.
The graph is generated ground truth, never hand-drawn.

The walk is LeanArchitect's `collectUsed`, less the constants that cannot lead to a node. That one
goes through all of Mathlib again for every node, ten minutes in all. A constant depends only on
constants of the modules its own module imports, so when none of those holds a tagged constant the
walk stops there (`reachesNode`).

Run inside the verify container (after `lake build MathFinLib.Blueprint`):

  `lake exe blueprint_export MathFinLib.Blueprint`

Additional arguments select labels for a focused local check. CI omits them to
infer dependencies for the entire blueprint.
-/

public meta section

open Lean Architect

/-- For each module of `env`, in import order: whether the walk has to enter its constants. It does
when the module or one it imports holds a tagged constant. It also does for every module of this
library and of BrownianMotion, where a `sorry` would have to be reported. -/
def reachesNode (env : Environment) (tagged : Array Name) : Array Bool := Id.run do
  let names := env.header.moduleNames
  let holds : Std.HashSet Name := .ofArray <| tagged.filterMap fun c ↦
    (env.getModuleIdxFor? c).bind fun i ↦ names[i.toNat]?
  let mut enter : NameSet := {}
  let mut out := #[]
  for m in names, data in env.header.moduleData do
    let e := holds.contains m || m.getRoot == `MathFinLib || m.getRoot == `BrownianMotion
      || data.imports.any fun i ↦ enter.contains i.module
    if e then enter := enter.insert m
    out := out.push e
  return out

/-- The nodes and axioms that `root` depends on, as `Architect.collectUsed` returns them: those of
the statement, and the others. -/
partial def usedNodes (env : Environment) (enter : Array Bool) (root : Name) :
    NameSet × NameSet := Id.run do
  let some info := env.find? root | return ({}, {})
  let run (cs : Array Name) := cs.forM go
  let ((), _, stmt) := (run info.type.getUsedConstants).run ({}, {})
  let ((), _, all) := (go root).run ({}, {})
  return (stmt, all \ stmt.erase ``sorryAx)
where
  go (c : Name) : StateM (NameSet × NameSet) Unit := do
    if (← get).1.contains c then return
    modify fun (seen, used) ↦ (seen.insert c, used)
    if c != root && (blueprintExt.find? env c).isSome then
      modify fun (seen, used) ↦ (seen, used.insert c)
      return
    let some info := env.find? c | return
    if info matches .axiomInfo _ then
      modify fun (seen, used) ↦ (seen, used.insert c)
      return
    unless (env.getModuleIdxFor? c).any (fun i ↦ enter[i.toNat]?.getD true) do return
    info.type.getUsedConstants.forM go
    if let some v := info.value? (allowOpaque := true) then v.getUsedConstants.forM go
    if let .inductInfo v := info then v.ctors.forM go

def main (args : List String) : IO Unit := do
  let module := ((args.head?).map (·.toName)).getD `MathFinLib.Blueprint
  runEnvOfImports #[module] {} do
    let contents ← getBlueprintContents module
    let env ← getEnv
    let enter := reachesNode env <| contents.filterMap fun
      | .node node => some node.name
      | _ => none
    let mut out : Array Json := #[]
    for c in contents do
      if let .node node := c then
        unless args.tail.isEmpty || args.tail.contains node.latexLabel do continue
        -- `InferredUses.uses` is already an array of blueprint *labels*
        -- (the transitive walk, resolved + explicit `uses :=` merged, excludes applied).
        let (inStmt, inProof) := usedNodes env enter node.name
        let (stmtUses, proofUses) ← match node.proof with
          | some proof => pure (← node.statement.inferUses node.latexLabel inStmt,
              ← proof.inferUses node.latexLabel inProof)
          | none => pure (← node.statement.inferUses node.latexLabel (inStmt ∪ inProof),
              InferredUses.empty)
        let usesLabels :=
          (stmtUses.uses ++ proofUses.uses).toList.eraseDups.filter
            (· ≠ node.latexLabel)
        out := out.push <| Json.mkObj [
          ("name", Json.str node.name.toString),
          ("label", Json.str node.latexLabel),
          ("title", node.title.map Json.str |>.getD Json.null),
          ("latexEnv", Json.str node.statement.latexEnv),
          ("text", Json.str node.statement.text),
          ("module", Json.str (node.location.map (·.module.toString) |>.getD "")),
          ("line", Json.num (node.location.map (·.range.pos.line) |>.getD 0)),
          ("file", Json.str (node.file.map (·.toString) |>.getD "")),
          ("leanOk", Json.bool (stmtUses.leanOk && proofUses.leanOk)),
          ("uses", Json.arr (usesLabels.toArray.map Json.str))
        ]
    IO.println (Json.arr out).pretty
