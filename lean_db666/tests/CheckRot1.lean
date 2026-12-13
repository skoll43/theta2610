import SymPair

/-!
Read the combined database, compare the complete generated base, and
check the two cubes blocked by clauses 288125 and 288131. Both leaves
have the very same LRAT bytes in the manifest.
-/

open Db666

private def replay (db : FastClauseDB) (proof : ByteArray) (idx : Nat) (cube : List Lit) :
    IO Unit := do
  let leaf := appendCubeUnitsFast db cube
  let (st, adds, dels) ← IO.ofExcept
    (verifyLratBytesFast proof (initFastState leaf theta2610BaseCnfVars))
  unless st.unsat && adds == 237 && dels == 235 do
    throw (IO.userError s!"unexpected verification result for leaf {idx}")
  IO.println s!"Leaf {idx} verified by LRAT with {adds} additions and {dels} deletions."
  -- Independently replay only the four hints of the last step.
  let short := "604234 0 604231 604232 288131 288125 0\n".toUTF8
  let (direct, a, d) ← IO.ofExcept
    (verifyLratBytesFast short (initFastState leaf theta2610BaseCnfVars))
  unless direct.unsat && a == 1 && d == 0 do
    throw (IO.userError s!"direct refutation failed on leaf {idx}")
  let broken := "604234 0 604231 604232 288125 0\n".toUTF8
  match verifyLratBytesFast broken (initFastState leaf theta2610BaseCnfVars) with
  | .error _ => pure ()
  | .ok (state,_,_) =>
    if state.unsat then throw (IO.userError "accepted missing unit hint")
  IO.println s!"Leaf {idx} verified in one RUP step. Missing unit hint rejected."

def main (args : List String) : IO Unit := do
  let [path, lrat] := args | throw (IO.userError "expected combined.cnf leaf_0.lrat")
  let (db, maxVar, count) ← IO.ofExcept (parseDimacsCnfFast (← IO.FS.readBinFile path))
  unless maxVar == theta2610BaseCnfVars && count == theta2610BaseCnfClauses &&
      db.size == count + 1 do throw (IO.userError "wrong database dimensions")
  let cuts := (db.toList.drop 484782).filterMap id
  unless cuts.length == 119449 && ThetaSym.primaryLayout db cuts &&
      cuts.all (fun c => c.all (fun l => decide (133 ≤ l.var))) do
    throw (IO.userError "prefix mismatch or cut outside order variables")
  IO.println "Matched the 484781 base clauses. All 119449 cuts use only IDs 133 through 1938."
  unless ThetaSym.pairPresent db do throw (IO.userError "missing blocking pair")
  for i in [288125,288131] do
    if ThetaSym.pairPresent (db.set! i none) then throw (IO.userError s!"ignored clause {i}")
  let both := theta2610IndexedLeaves293.filter (fun p => ThetaSym.blocked p.2)
  unless both.map Prod.fst == [0,1] do throw (IO.userError "unexpected blocked leaves")
  let proof ← IO.FS.readBinFile lrat
  for (idx,cube) in both do replay db proof idx cube
