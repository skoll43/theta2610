import D2SecondBlocks
import D2FirstPairs
import D2SecondCallers

/-!
# D2-05. Exhaustion of the chord-pair calls

The field allocation is in strictly increasing edge order. The nested
loop calls the second-arm test once for each pair f < g, including adjacent
edges. The recorded inputs include the signs of both bank literals.
-/

namespace Db666.D2Geometry

open D2Incidence Theta2610Encoder KSignedSum D2Orientation

namespace SecondBlock

open ChordInput

def fields (b : SecondBlock) := b.base.fields

def pairs (b : SecondBlock) : List SecondCall :=
  let fs := b.fields
  fs.flatMap fun x => fs.filterMap fun y =>
    if x.1.f < y.1.f then some (SecondCall.pair x.1 x.2 y.1 y.2) else none

def pairKeys (b : SecondBlock) := b.calls.map fun x => (x.1.f,x.1.g)

def fullPairs (b : SecondBlock) : Bool :=
  decide (b.calls.map Prod.fst = b.pairs) && decide (b.pairKeys.Nodup)

theorem fullPairs_iff (b : SecondBlock) :
    b.fullPairs = true ↔ b.calls.map Prod.fst = b.pairs ∧ b.pairKeys.Nodup := by
  simp [fullPairs]

variable {b : SecondBlock} {p : SecondCall} {q d : ChordInput} {n m : ℕ}

theorem field_cut (mem : (q,n) ∈ b.fields) : q.c = b.base.base.cut :=
  mem_forCut.mp (mem_alloc.mp ⟨n,mem⟩)

theorem mem_pairs :
    p ∈ b.pairs ↔ ∃ q n d m, (q,n) ∈ b.fields ∧ (d,m) ∈ b.fields ∧
      q.f < d.f ∧ p = SecondCall.pair q n d m := by
  simp only [pairs,List.mem_flatMap,List.mem_filterMap]
  constructor
  · rintro ⟨⟨q,n⟩,hq,⟨d,m⟩,hd,he⟩
    split at he
    · exact ⟨q,n,d,m,hq,hd,by assumption,(Option.some.inj he).symm⟩
    · contradiction
  · rintro ⟨q,n,d,m,hq,hd,lt,rfl⟩
    exact ⟨(q,n),hq,(d,m),hd,ite_eq_left lt⟩

theorem rows_iff (full : b.fullPairs = true) (mirror : Bool) :
    (∃ z out, (p,z,out) ∈ (b.run mirror).rows) ↔ p ∈ b.pairs := by
  rw [← ((fullPairs_iff b).mp full).1,← SecondCache.run_keys b.base.base.cut
    (secondIndex mirror b.base.base.cut) SecondCache.empty]
  simp [run,List.mem_map]

theorem pair_present (full : b.fullPairs = true) (mirror : Bool)
    (hq : q.c = b.base.base.cut) (hd : d.c = b.base.base.cut) (lt : q.f < d.f) :
    ∃ n m z out, (q,n) ∈ b.fields ∧ (d,m) ∈ b.fields ∧
      (SecondCall.pair q n d m,z,out) ∈ (b.run mirror).rows := by
  obtain ⟨n,hn⟩ := (mem_alloc (first := b.base.base.first)).mpr (mem_forCut.mpr hq)
  obtain ⟨m,hm⟩ := (mem_alloc (first := b.base.base.first)).mpr (mem_forCut.mpr hd)
  obtain ⟨z,out,row⟩ := (rows_iff (p := SecondCall.pair q n d m) full mirror).mpr
    (mem_pairs.mpr ⟨q,n,d,m,hn,hm,lt,rfl⟩)
  exact ⟨n,m,z,out,hn,hm,row⟩

theorem no_duplicate_pairs (full : b.fullPairs = true) (mirror : Bool) :
    ((b.run mirror).rows.map fun x => (x.1.f,x.1.g)).Nodup := by
  have h := congrArg (List.map (fun p : SecondCall => (p.f,p.g)))
    (SecondCache.run_keys b.base.base.cut (secondIndex mirror b.base.base.cut) SecondCache.empty b.calls)
  simp only [List.map_map,Function.comp_def] at h
  rw [run,h]
  exact ((fullPairs_iff b).mp full).2

end SecondBlock
end Db666.D2Geometry
