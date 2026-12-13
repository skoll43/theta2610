import D2MeetAllocation
import D2ChordEncoding

/-!
# D2-03. Several complete cut blocks with independent local caches

The layout checker uses recorded variable numbers. Other families of
clauses may intervene, so neither the cursors nor the blocks are assumed
to be contiguous. The CNF here contains only chord fields and queries.
-/

namespace Db666.D2Geometry

open D2Incidence Theta2610Encoder KSignedSum

structure MeetBlock where
  cut : Cut theta2610SimpleGraph
  first : ℕ
  calls : MeetCache.Calls

namespace MeetBlock

open ChordInput

def inputs (b : MeetBlock) := forCut b.cut
def queries (b : MeetBlock) := MeetCache.run MeetCache.empty b.calls
def afterFields (b : MeetBlock) := b.first + usage b.inputs
def cnf (b : MeetBlock) : CNF := batchCNF b.inputs b.first ++ b.queries.cnf

def sameCut (x y : Cut theta2610SimpleGraph) : Bool :=
  x.e1 == y.e1 && x.e2 == y.e2 && x.u == y.u && x.v1 == y.v1 && x.v2 == y.v2

def plan (c : Cut theta2610SimpleGraph) : MeetCache → ℕ → MeetCache.Calls → Bool
  | _, _, [] => true
  | h, start, (p,n) :: xs =>
    let s := MeetCache.step h p n
    sameCut p.q.c c && decide (start ≤ n) && plan c s.cache s.next xs

def ready (b : MeetBlock) : Bool :=
  decide (1939 ≤ b.first) && plan b.cut MeetCache.empty b.afterFields b.calls

def precedes (clauses : CNF) (d : MeetBlock) : Bool :=
  clauses.all fun k => k.all fun l => decide (l.var < d.first)

def before (b d : MeetBlock) : Bool := precedes b.cnf d

def check : List MeetBlock → Bool
  | [] => true
  | b :: bs =>
    let clauses := b.cnf
    b.ready && bs.all (precedes clauses) && check bs

theorem sameCut_iff (x y : Cut theta2610SimpleGraph) : sameCut x y = true ↔ x = y := by
  cases x
  cases y
  simp [sameCut,and_assoc]

theorem plan_iff (c : Cut theta2610SimpleGraph) (h : MeetCache) (start : ℕ)
    (xs : MeetCache.Calls) :
    plan c h start xs = true ↔ MeetCache.Local c xs ∧ MeetCache.Scheduled h start xs := by
  induction xs generalizing h start with
  | nil => simp [plan,MeetCache.Local,MeetCache.Scheduled]
  | cons x xs ih =>
    obtain ⟨p,n⟩ := x
    simp only [plan,Bool.and_eq_true,sameCut_iff,decide_eq_true_eq,ih,MeetCache.Scheduled]
    constructor
    · rintro ⟨⟨eq,lo⟩,tail,sch⟩
      refine ⟨?_,lo,sch⟩
      intro q m mem
      rcases List.mem_cons.mp mem with he | he
      · cases he; exact eq
      · exact tail q m he
    · rintro ⟨all,lo,sch⟩
      exact ⟨⟨all p n List.mem_cons_self,lo⟩,
        fun q m mem => all q m (List.mem_cons_of_mem _ mem),sch⟩

theorem ready_iff (b : MeetBlock) :
    b.ready = true ↔ 1939 ≤ b.first ∧ MeetCache.Local b.cut b.calls ∧
      MeetCache.Scheduled MeetCache.empty b.afterFields b.calls := by
  simp only [ready,Bool.and_eq_true,decide_eq_true_eq,plan_iff]

theorem before_iff (b d : MeetBlock) :
    b.before d = true ↔ ∀ k ∈ b.cnf, ∀ l ∈ k, l.var < d.first := by
  simp [before,precedes]

theorem check_cons (b : MeetBlock) (bs : List MeetBlock) :
    check (b :: bs) = true ↔ (b.ready = true ∧ ∀ d ∈ bs, b.before d = true) ∧ check bs = true := by
  simp only [check,Bool.and_eq_true,List.all_eq_true,before]

end MeetBlock
end Db666.D2Geometry
