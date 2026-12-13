import Db666Verify.LratVerifyFast

/-!
# LratCliFast: Standalone Native CLI for Verified $O(1)$ Streaming LRAT Checker

Thin CLI entry point wired directly to `Db666.parseDimacsCnfFast`, `Db666.initFastState`,
and `Db666.verifyLratBytesFast` (proved sound by `Db666.verifyLratBytesFast_sound`).
-/

/-! ## 5. Standalone Native CLI Entry Point -/

/-- CLI entry point: `.lake/build/bin/lrat_check_fast <cnf_path> <lrat_path>`. -/
def main (args : List String) : IO UInt32 := do
  match args with
  | [cnfPath, lratPath] =>
    let cnfBytes ←
      try IO.FS.readBinFile (System.FilePath.mk cnfPath)
      catch e =>
        IO.eprintln s!"FAILED: could not read CNF file '{cnfPath}': {e}"
        return 1
    let lratBytes ←
      try IO.FS.readBinFile (System.FilePath.mk lratPath)
      catch e =>
        IO.eprintln s!"FAILED: could not read LRAT file '{lratPath}': {e}"
        return 1
    match Db666.parseDimacsCnfFast cnfBytes with
    | .error err =>
      IO.eprintln s!"FAILED: CNF parse error: {err}"
      return 1
    | .ok (db, maxVar, numClauses) =>
      let st0 := Db666.initFastState db maxVar
      match Db666.verifyLratBytesFast lratBytes st0 with
      | .error err =>
        IO.eprintln s!"FAILED: {err}"
        return 1
      | .ok (st', addSteps, delSteps) =>
        if st'.unsat then
          IO.println s!"VERIFIED UNSAT: {numClauses} clauses, {addSteps + delSteps} LRAT steps ({addSteps} add, {delSteps} del)"
          return 0
        else
          IO.eprintln s!"FAILED: LRAT proof ended without deriving empty clause ({numClauses} clauses, {addSteps + delSteps} LRAT steps)"
          return 1
  | _ =>
    IO.eprintln "Usage: lrat_check_fast <cnf_path> <lrat_path>"
    return 1
