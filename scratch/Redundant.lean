import Lean
import MathFinLib
open Lean Meta LibrarySearch

/-- Modules counted as ours. -/
def isOurs (env : Environment) (pre : Name) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some i => pre.isPrefixOf env.header.moduleNames[i.toNat]!
  | none => false

def isAuto (env : Environment) (n : Name) : Bool :=
  let s := (privateToUserName n).toString
  n.isInternalDetail || (privateToUserName n).isInternalDetail || isReservedName env n ||
    (s.splitOn "._").length > 1 || s.endsWith ".injEq" || s.endsWith ".sizeOf_spec" ||
    s.endsWith ".inj" || s.endsWith ".noConfusion" || s.endsWith ".eta" || s.endsWith ".ext_iff"

def closes (cand : Candidate) : MetaM Bool := do
  let ((goal, mctx), (name, mod)) := cand
  setMCtx mctx
  let lem ← mkLibrarySearchLemma name mod
  let gs ← goal.apply lem { allowSynthFailures := true }
  let r ← LibrarySearch.solveByElim [] (exfalso := false) gs (maxDepth := 4)
  return r.isEmpty

/-- The first declaration outside our modules that closes the statement in one application. -/
def findOne (pre : Name) (type : Expr) : MetaM (Option (Name × DeclMod)) := do
  let env ← getEnv
  let g ← mkFreshExprMVar type
  let (_, goal) ← g.mvarId!.intros
  goal.withContext do
    let find : CandidateFinder := fun e ↦ do
      return (← libSearchFindDecls e).filter fun (n, _) ↦ !isOurs env pre n
    let cands ← librarySearchSymm find goal
    let s ← saveState
    for c in cands do
      if ← tryCatchRuntimeEx (closes c) (fun e ↦ do
          if e.isMaxHeartbeat then throw e else pure false) then
        return some c.2
      restoreState s
    return none

def run (pre : Name) (shard shards : Nat) : MetaM Unit := do
  let env ← getEnv
  let mut names : Array Name := #[]
  let mut pure' := 0
  let mut total := 0
  for (n, c) in env.constants.map₁.toList do
    unless c.isTheorem && isOurs env pre n && !isAuto env n do continue
    total := total + 1
    if c.type.getUsedConstants.any (isOurs env pre) then continue
    pure' := pure' + 1
    names := names.push n
  let sorted := names.qsort (fun a b ↦ a.toString < b.toString)
  IO.println s!"TOTAL {total} WITHOUT_OUR_OBJECTS {pure'}"
  let mut i := 0
  for n in sorted do
    i := i + 1
    unless i % shards == shard do continue
    let some c := env.find? n | continue
    let t0 ← IO.monoMsNow
    let r ← tryCatchRuntimeEx
      (withoutModifyingState <| withTheReader Core.Context
        (fun c ↦ { c with maxHeartbeats := 100000 * 1000 }) <| withCurrHeartbeats do
          return some (← findOne pre c.type))
      (fun _ ↦ pure none)
    let dt := (← IO.monoMsNow) - t0
    let m := env.header.moduleNames[(env.getModuleIdxFor? n).get!.toNat]!
    match r with
    | none => IO.println s!"TIME {privateToUserName n}\t{m}\t{dt}"
    | some none => IO.println s!"NONE {privateToUserName n}\t{m}\t{dt}"
    | some (some (k, d)) =>
      let km := (env.getModuleIdxFor? k).map (env.header.moduleNames[·.toNat]!)
      let ds := match d with | .none => "" | .mp => ".mp" | .mpr => ".mpr"
      IO.println s!"HIT {privateToUserName n}\t{m}\t{k}{ds}\t{km.getD .anonymous}\t{dt}"

run_meta do
  let g := fun (s : String) (d : Nat) ↦ do return ((← IO.getEnv s).bind (·.toNat?)).getD d
  run ((← IO.getEnv "OURS").getD "MathFinLib").toName (← g "SHARD" 0) (← g "SHARDS" 1)
