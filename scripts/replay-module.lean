import LeanChecker

/- The 4.36 leanchecker CLI treats a module name as a namespace prefix. Call its
single-module entry point directly so a parent and its children replay separately. -/
open Lean in
private unsafe def replaySelectedModule : IO Unit := do
  let some target ← IO.getEnv "MATHFINLIB_REPLAY_MODULE"
    | throw (IO.userError "MATHFINLIB_REPLAY_MODULE is required")
  initSearchPath (← findSysroot)
  replayFromImports target.toName
  IO.println s!"Kernel accepted {target}"

#eval replaySelectedModule
