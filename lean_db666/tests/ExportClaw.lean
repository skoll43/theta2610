import K13Prefix

open Db666 Db666.K13

private def expr : E → String
  | .input l => s!".input ⟨{l.var},{l.pol}⟩"
  | .neg x => s!".neg ({expr x})"
  | .xor x y => s!".xor ({expr x}) ({expr y})"
  | .conj x y => s!".conj ({expr x}) ({expr y})"
  | .bank x y o => s!".bank ({expr x}) ({expr y}) ({expr o})"
  | .side p f i j z => s!".side {p} {f.val} {i.val} {j.val} {z.val}"

private def underlying : E → E
  | .neg x => underlying x
  | e => e

private def signed (l : Lit) : String :=
  (if l.pol then "" else "-") ++ toString l.var

private def render (ls : List Lit) : String := String.intercalate " " (ls.map signed)

private def sites (p : Bool) : Array String := Id.run do
  let mut out := #[]
  let cs := chords p
  for c in cs, i in [:cs.length] do
    for d in cs, j in [:cs.length] do
      if c.f < d.f then
        out := out.push s!"P {p.toNat} {i} {j}"
  for _ in cs, i in [:cs.length] do
    for z in vertices p do
      for g in D2ThetaRotation.incident z do
        for k in [:(legs p z g).length] do
          out := out.push s!"L {p.toNat} {i} {z.val} {g.val} {k}"
  return out

private def dump (signals groups cnf : IO.FS.Handle) : IO Unit := do
  let mut fresh := 63593
  let mut start := 324142
  for p in [false,true] do
    let tags := sites p
    let mut index := 0
    let mut count := 0
    let mut b := Pool.start fresh
    let ps := program p
    for op in ps do
      let a := instruction op b
      let n := a.cnf.length
      let mut tag := ""
      let mut inputs := []
      match op with
      | .check q =>
        unless b.next == a.pool.next && index < tags.size do
          throw (IO.userError s!"Bad check at {start}")
        tag := tags[index]!
        inputs := q.inputs
        index := index + 1
        unless q.emit b.lit == a.cnf do throw (IO.userError s!"Wrong equation CNF at {start}")
      | .get raw | .fresh raw =>
        let e := underlying raw
        if a.pool.next != b.next then
          unless a.pool.next == b.next + 1 && a.pool.cache[e]? == some b.next do
            throw (IO.userError s!"Unexpected allocation for {repr e} at {start}")
          signals.putStrLn s!"{b.next}\t{expr e}"
          tag := match e with
            | .xor .. => s!"X {b.next}"
            | .conj .. => s!"A {b.next}"
            | .bank .. => s!"B {b.next}"
            | _ => ""
          inputs := e.deps
          unless define e b == a.cnf do throw (IO.userError s!"Wrong gate CNF at {start}")
      if n > 0 then
        unless !tag.isEmpty do throw (IO.userError s!"Missing tag at {start}")
        let ls := inputs.map b.lit
        unless ls.all (fun l => 0 < l.var && l.var < b.next) do
          throw (IO.userError s!"Bad operands at {start}")
        groups.putStrLn s!"{start} {n} {tag} {render ls}"
        for row in a.cnf do cnf.putStrLn (render row ++ " 0")
        count := count + 1
      b := a.pool
      start := start+n
    unless index == tags.size do throw (IO.userError "Missing equation")
    IO.println s!"pole {p} ops {ps.length} checks {index} groups {count} signals {b.next-fresh} next {b.next} clause {start}"
    fresh := b.next
  unless fresh == 83783 && start == 445550 do throw (IO.userError "Unexpected final cursor")

def main : IO Unit := do
  IO.FS.withFile "signals.tsv" .write fun signals =>
    IO.FS.withFile "groups.txt" .write fun groups =>
      IO.FS.withFile "rows.cnf" .write fun cnf => dump signals groups cnf
