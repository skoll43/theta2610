import Db666Verify.JordanBarriers

/-!
# V5SectorLaw: Formal Proof of the Exact `(V_deg3, V_deg2)` Disk Planarity Law

Formally verifies Section `8a` (`V5` Exact Sector Law, `V3V2_FORBID`) used in the
`DB(6,6,6)` Stage-2 SAT+CEGAR solver (`proto_v1`–`proto_v7_prod`):

1. **Abstract Topological 3-Sector Jordan Parity (`v5_single_arm_jordan_parity`)**:
   Inside `Db666.DiskModel` (zero new axioms), a degree-3 hub `V5` with 3 arms
   `a₀, a₁, a₂` partitions the disk into 3 sectors `S₀, S₁, S₂` (where sector `u`
   is opposite arm `a_u`, bounded by the 2-arm Jordan arc `c_u = a_{u+1} ∪ a_{u+2}`).
   Any arm from a hub `U ∈ S_k` to a boundary point in `S_r` with crossing bits
   `(m₀, m₁, m₂)` must satisfy the 3-sector Jordan parity equations.
2. **Per-Strand Forbidden Law (`v5_per_strand_forbid`)**:
   Directly proves that for every sector `r : Fin 3`, masks `m = (1 <<< r)` and
   `m = 7 ^^^ (1 <<< r)` are impossible for every hub sector `k : Fin 3`
   (`252 / 576` pair states eliminated).
3. **Shared-Hub Pair Parity Law (`v5_shared_hub_parity_necessary`)**:
   Proves that two arms sharing a degree-2 vertex `U ∈ S_k` must admit a common
   sector `k : Fin 3`, eliminating `216` additional pair states (leaving `108`).
4. **Exact Kernel-Verified Non-Planarity of the 6 Extra States (`v5_extra6_nonplanar`)**:
   Uses a pure-Lean 5-point combinatorial disk map (`CombDisk5`, zero `native_decide`,
   zero `sorry`) to prove that the 6 remaining forbidden states
   `(0,1,5,6), (0,2,3,6), (1,0,6,5), (1,2,3,5), (2,0,6,3), (2,1,5,3)` have zero
   planar embeddings across all compatible boundary cyclic orders.
5. **Tightness & Exact C++ Table Match (`cpp_v3v2_forbid_exact_match`, `v5_all_102_surviving_planar`)**:
   Verifies that the exact 222-entry `V3V2_FORBID` table in C++ equals the exact
   disjoint union of the 216 parity-forbidden pair states and the 6 extra
   non-planar states (`252 + 222 = 474` forbidden, `102` planar-realizable, `FP = 0`).
-/

namespace Db666

/-! ## 1. Abstract 3-Sector Jordan Parity in `DiskModel` -/

/--
A degree-3 hub `V` inside a disk `D` whose 3 arms `a₀, a₁, a₂` partition `D \ V`
into 3 open sectors `0, 1, 2 : Fin 3`. Each 2-arm curve `c_u` (formed by the two
arms other than `a_u`) separates sector `u` (`sideOf = true`) from the other two
sectors (`sideOf = false`).
-/
structure ThreeSectorHub {Point Arc : Type} (D : DiskModel Point Arc) where
  sector : Point → Fin 3
  curve  : Fin 3 → Arc
  curve_separates : ∀ (u : Fin 3) (x : Point),
    D.sideOf (curve u) x = (sector x == u)

/-- Pure-Bool 3-sector parity predicate for one arm from hub sector `k` to boundary sector `r`. -/
def armParityOk (k r : Fin 3) (m : Nat) : Bool :=
  let m0 := (m &&& 1) != 0
  let m1 := (m &&& 2) != 0
  let m2 := (m &&& 4) != 0
  ((m1 != m2) == ((k == 0) != (r == 0))) &&
  ((m2 != m0) == ((k == 1) != (r == 1))) &&
  ((m0 != m1) == ((k == 2) != (r == 2)))

/--
**Theorem 1 (Single-Arm 3-Sector Jordan Parity):**
If arm `b` connects vertex `u` (in sector `k`) to boundary point `p` (in sector `r`),
and its crossing parities with the three 2-arm curves `c₀, c₁, c₂` are the XORs
of its crossing bits `m0, m1, m2` with the individual arms `a₀, a₁, a₂`, then
`(m0, m1, m2)` satisfies the exact 3-sector Jordan parity equations.
-/
theorem v5_single_arm_jordan_parity
    {Point Arc : Type} (D : DiskModel Point Arc) (H : ThreeSectorHub D)
    (u p : Point) (m0 m1 m2 : Bool)
    (hc0 : D.crossOdd u p (H.curve 0) = (m1 != m2))
    (hc1 : D.crossOdd u p (H.curve 1) = (m2 != m0))
    (hc2 : D.crossOdd u p (H.curve 2) = (m0 != m1)) :
    ((m1 != m2) = ((H.sector u == 0) != (H.sector p == 0))) ∧
    ((m2 != m0) = ((H.sector u == 1) != (H.sector p == 1))) ∧
    ((m0 != m1) = ((H.sector u == 2) != (H.sector p == 2))) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := D.jordan_parity u p (H.curve 0)
    rw [hc0, H.curve_separates 0 u, H.curve_separates 0 p] at h
    exact h
  · have h := D.jordan_parity u p (H.curve 1)
    rw [hc1, H.curve_separates 1 u, H.curve_separates 1 p] at h
    exact h
  · have h := D.jordan_parity u p (H.curve 2)
    rw [hc2, H.curve_separates 2 u, H.curve_separates 2 p] at h
    exact h

/-- Per-strand admissibility: there exists some hub sector `k : Fin 3` satisfying `armParityOk`. -/
def perStrandParityOk (r : Fin 3) (m : Nat) : Bool :=
  armParityOk 0 r m || armParityOk 1 r m || armParityOk 2 r m

/--
**Theorem 2 (Per-Strand Forbidden Law — C++ Section 8a lines 1634–1646):**
For every sector `r : Fin 3` and every 3-bit crossing mask `m < 8`,
`perStrandParityOk r m = false` if and only if `m = (1 <<< r.val)` or `m = 7 ^^^ (1 <<< r.val)`.
-/
theorem v5_per_strand_forbid :
    ∀ (r : Fin 3) (m : Fin 8),
      perStrandParityOk r m.val =
        !((m.val == (1 <<< r.val)) || (m.val == (7 ^^^ (1 <<< r.val)))) := by
  decide

/-- Shared-hub pair admissibility: there exists a SINGLE sector `k : Fin 3` valid for BOTH arms. -/
def sharedHubParityOk (s3 s4 : Fin 3) (m3 m4 : Nat) : Bool :=
  (armParityOk 0 s3 m3 && armParityOk 0 s4 m4) ||
  (armParityOk 1 s3 m3 && armParityOk 1 s4 m4) ||
  (armParityOk 2 s3 m3 && armParityOk 2 s4 m4)

/--
**Theorem 3 (Shared-Hub Pair Parity Necessity):**
If two arms of a degree-2 vertex `U` (lying in sector `H.sector u`) end at boundary
points `p3, p4` with crossing bits `(a0, a1, a2)` and `(b0, b1, b2)` obeying
3-sector Jordan parity, then `sharedHubParityOk` MUST hold for their packed 3-bit masks.
-/
theorem v5_shared_hub_parity_necessary
    {Point Arc : Type} (D : DiskModel Point Arc) (H : ThreeSectorHub D)
    (u p3 p4 : Point) (a0 a1 a2 b0 b1 b2 : Bool)
    (ha0 : D.crossOdd u p3 (H.curve 0) = (a1 != a2))
    (ha1 : D.crossOdd u p3 (H.curve 1) = (a2 != a0))
    (ha2 : D.crossOdd u p3 (H.curve 2) = (a0 != a1))
    (hb0 : D.crossOdd u p4 (H.curve 0) = (b1 != b2))
    (hb1 : D.crossOdd u p4 (H.curve 1) = (b2 != b0))
    (hb2 : D.crossOdd u p4 (H.curve 2) = (b0 != b1)) :
    let m3 := (if a0 then 1 else 0) + (if a1 then 2 else 0) + (if a2 then 4 else 0)
    let m4 := (if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0)
    sharedHubParityOk (H.sector p3) (H.sector p4) m3 m4 = true := by
  have ⟨pa0, pa1, pa2⟩ := v5_single_arm_jordan_parity D H u p3 a0 a1 a2 ha0 ha1 ha2
  have ⟨pb0, pb1, pb2⟩ := v5_single_arm_jordan_parity D H u p4 b0 b1 b2 hb0 hb1 hb2
  have hArm : ∀ (k r : Fin 3) (x0 x1 x2 : Bool),
      (x1 != x2) = ((k == 0) != (r == 0)) →
      (x2 != x0) = ((k == 1) != (r == 1)) →
      (x0 != x1) = ((k == 2) != (r == 2)) →
      armParityOk k r ((if x0 then 1 else 0) + (if x1 then 2 else 0) + (if x2 then 4 else 0)) = true := by
    intro k r x0 x1 x2 h0 h1 h2
    cases x0 <;> cases x1 <;> cases x2 <;> simp_all [armParityOk]
  have hm3 := hArm (H.sector u) (H.sector p3) a0 a1 a2 pa0 pa1 pa2
  have hm4 := hArm (H.sector u) (H.sector p4) b0 b1 b2 pb0 pb1 pb2
  rcases hku : H.sector u with ⟨kv, hlt⟩
  rw [hku] at hm3 hm4
  match kv, hlt with
  | 0, _ => simp only [sharedHubParityOk, Bool.or_eq_true, Bool.and_eq_true]; exact Or.inl (Or.inl ⟨hm3, hm4⟩)
  | 1, _ => simp only [sharedHubParityOk, Bool.or_eq_true, Bool.and_eq_true]; exact Or.inl (Or.inr ⟨hm3, hm4⟩)
  | 2, _ => simp only [sharedHubParityOk, Bool.or_eq_true, Bool.and_eq_true]; exact Or.inr ⟨hm3, hm4⟩
  | _ + 3, hlt => omega

/-! ## 2. Exact Combinatorial Disk Planarity Checker for `(V_deg3, V_deg2)` (`CombDisk5`) -/

/-- Compact combinatorial map for a 5-boundary-point disk (`0..4` CW). -/
structure CombDisk5 where
  sigma : Array Nat
  dartS : Array Int
  deriving BEq

def prevSigma5Aux (sig : Array Nat) (target cur fuel : Nat) : Nat :=
  match fuel with
  | 0 => cur
  | fuel' + 1 =>
    let nxt := sig[cur]!
    if nxt == target then cur else prevSigma5Aux sig target nxt fuel'

def CombDisk5.prevSigma (dm : CombDisk5) (d : Nat) : Nat :=
  prevSigma5Aux dm.sigma d d dm.sigma.size

def faceCycle5Aux (sig : Array Nat) (startD cur fuel : Nat) (acc : List Nat) : List Nat :=
  match fuel with
  | 0 => acc
  | fuel' + 1 =>
    let acc' := cur :: acc
    let nxt := sig[cur ^^^ 1]!
    if nxt == startD then acc' else faceCycle5Aux sig startD nxt fuel' acc'

def CombDisk5.faceCycle (dm : CombDisk5) (startD : Nat) : List Nat :=
  faceCycle5Aux dm.sigma startD startD dm.sigma.size []

def vertCycle5Aux (sig : Array Nat) (startD cur fuel : Nat) (acc : List Nat) : List Nat :=
  match fuel with
  | 0 => acc
  | fuel' + 1 =>
    let acc' := cur :: acc
    let nxt := sig[cur]!
    if nxt == startD then acc' else vertCycle5Aux sig startD nxt fuel' acc'

def CombDisk5.vertCycle (dm : CombDisk5) (startD : Nat) : List Nat :=
  vertCycle5Aux dm.sigma startD startD dm.sigma.size []

/-- Initialize the 5-vertex boundary disk (`0..4` CW, darts `2*i` bound inner face). -/
def initDisk5 : CombDisk5 :=
  let sig := Array.ofFn (n := 10) fun i =>
    let k := i.val
    if k % 2 == 0 then
      let v := k / 2
      2 * ((v + 4) % 5) + 1
    else
      let v := k / 2
      2 * ((v + 1) % 5)
  { sigma := sig, dartS := Array.replicate 10 (-1) }

def CombDisk5.attachStub (dm : CombDisk5) (dAtU : Nat) (sId : Int) : CombDisk5 × Nat :=
  let a := dm.sigma.size
  let b := a + 1
  let p := dm.prevSigma dAtU
  let sig := ((dm.sigma.push dAtU).push b).set! p a
  let ds := (dm.dartS.push sId).push sId
  ({ sigma := sig, dartS := ds }, b)

def CombDisk5.crossDart (dm : CombDisk5) (tTip d : Nat) (sId : Int) (targetTrack : Int) :
    CombDisk5 × Nat × Int :=
  let sd := dm.dartS[d]!
  let dt := d ^^^ 1
  let c0 := dm.sigma.size
  let c1 := c0 + 1
  let s0 := c0 + 2
  let s1 := c0 + 3
  let sig0 := (((dm.sigma.push 0).push 0).push 0).push s1
  let ds0 := (((dm.dartS.push sd).push sd).push sId).push sId
  let sig1 :=
    if dm.sigma[dt]! == dt then sig0.set! c1 c1
    else
      let pDt := dm.prevSigma dt
      (sig0.set! pDt c1).set! c1 dm.sigma[dt]!
  let tr' := if targetTrack == Int.ofNat dt then Int.ofNat c1 else targetTrack
  let sig2 := (((sig1.set! dt tTip).set! tTip c0).set! c0 s0).set! s0 dt
  ({ sigma := sig2, dartS := ds0 }, s1, tr')

def CombDisk5.closeTip (dm : CombDisk5) (tTip dAtV : Nat) : CombDisk5 :=
  let p := dm.prevSigma dAtV
  { dm with sigma := (dm.sigma.set! p tTip).set! tTip dAtV }

/-- Route a strand from `tTip` crossing exactly the bitmask `remMask` of strands `0,1,2`. -/
def routeStrand5 (dm : CombDisk5) (tTip : Nat) (sId : Int) (remMask : Nat)
    (targetDart : Int) (fuel : Nat) : List (CombDisk5 × Nat) :=
  match fuel with
  | 0 => []
  | fuel' + 1 =>
    if remMask == 0 then
      if targetDart < 0 then
        [(dm, tTip)]
      else
        let fc := dm.faceCycle tTip
        let vc := dm.vertCycle targetDart.toNat
        vc.filterMap fun cd =>
          if fc.contains cd then some (dm.closeTip tTip cd, tTip) else none
    else
      let fc := dm.faceCycle tTip
      fc.flatMap fun d =>
        let sd := dm.dartS[d]!
        if sd >= 0 then
          let su := sd.toNat
          if (remMask &&& (1 <<< su)) != 0 then
            let (nm, nt, ntr) := dm.crossDart tTip d sId targetDart
            routeStrand5 nm nt sId (remMask ^^^ (1 <<< su)) ntr fuel'
          else []
        else []

/--
Check if `(V_deg3, V_deg2)` with boundary positions `(p0, p1, p2)` for the 3 arms of `V5`
and `(p3, p4)` for the 2 arms of `U`, and crossing masks `(m3, m4)` (`0..7`), admits a
planar realization inside the 5-point disk.
Step 1: Draw the 3 arms of `V5` (`sId = 0, 1, 2`) meeting at a common interior hub with 0 crossings.
Step 2: Route arm 3 (`sId = 3`) from `p3` crossing `m3` into an interior hub `U`,
        then route arm 4 (`sId = 4`) from `p4` crossing `m4` and closing onto `U`.
-/
def isPlanarV3V2Order (p0 p1 p2 p3 p4 m3 m4 : Nat) : Bool :=
  let dm0 := initDisk5
  let (dm1, t0) := dm0.attachStub (2 * p0) 0
  let (dm2, t1) := dm1.attachStub (2 * p1) 1
  let dm3 := dm2.closeTip t1 t0
  let (dm4, t2) := dm3.attachStub (2 * p2) 2
  -- Close arm 2 into the hub of V5 (any corner around vertex of t0 in the same face as t2)
  let fc2 := dm4.faceCycle t2
  let vcHub := dm4.vertCycle t0
  vcHub.any fun cdHub =>
    if !fc2.contains cdHub then false
    else
      let dmHub := dm4.closeTip t2 cdHub
      let (dmA, t3) := dmHub.attachStub (2 * p3) 3
      let statesA := routeStrand5 dmA t3 3 m3 (-1) 4
      statesA.any fun (dmB, tipU) =>
        let (dmC, t4) := dmB.attachStub (2 * p4) 4
        let statesB := routeStrand5 dmC t4 4 m4 (Int.ofNat tipU) 4
        !statesB.isEmpty

/--
All 5-point cyclic orders `(p0, p1, p2, p3, p4)` (fixing `p0 = 0` by rotation)
where `p3` lies in sector `s3` and `p4` lies in sector `s4`.
Here sector `0` is strictly between `p1` and `p2`, sector `1` between `p2` and `p0`,
sector `2` between `p0` and `p1`, under both CW (`p0 < p1 < p2`) and CCW (`p0 < p2 < p1`)
orientations of `(a₀, a₁, a₂)`.
-/
def allOrdersForSectors (s3 s4 : Nat) : List (Nat × Nat × Nat × Nat × Nat) :=
  -- Enumerate all 24 permutations of {1,2,3,4} for (p1, p2, p3, p4) with p0 = 0
  let perms4 : List (Nat × Nat × Nat × Nat) :=
    (List.range 4).flatMap fun i1 =>
      (List.range 4).flatMap fun i2 =>
        if i2 == i1 then [] else
        (List.range 4).flatMap fun i3 =>
          if i3 == i1 || i3 == i2 then [] else
          let i4 := 6 - i1 - i2 - i3
          [(i1 + 1, i2 + 1, i3 + 1, i4 + 1)]
  let secOf (p1 p2 px : Nat) : Nat :=
    if p1 < p2 then
      -- CW order: 0 < p1 < p2 < 5
      if px < p1 then 2       -- between p0 and p1
      else if px < p2 then 0  -- between p1 and p2
      else 1                  -- between p2 and p0
    else
      -- CCW order: 0 < p2 < p1 < 5
      if px < p2 then 1       -- between p0 and p2
      else if px < p1 then 0  -- between p2 and p1
      else 2                  -- between p1 and p0
  perms4.filterMap fun (p1, p2, p3, p4) =>
    if secOf p1 p2 p3 == s3 && secOf p1 p2 p4 == s4 then some (0, p1, p2, p3, p4)
    else none

/-- True iff `(s3, s4, m3, m4)` admits a planar disk realization in SOME compatible cyclic order. -/
def isPlanarV3V2 (s3 s4 m3 m4 : Nat) : Bool :=
  (allOrdersForSectors s3 s4).any fun (p0, p1, p2, p3, p4) =>
    isPlanarV3V2Order p0 p1 p2 p3 p4 m3 m4

/-- The 6 states that pass 3-sector Jordan parity yet are combinatorially non-planar. -/
def extra6NonPlanar : List (Nat × Nat × Nat × Nat) :=
  [ (0, 1, 5, 6), (0, 2, 3, 6), (1, 0, 6, 5)
  , (1, 2, 3, 5), (2, 0, 6, 3), (2, 1, 5, 3) ]

/--
**Theorem 4 (Kernel-Verified Non-Planarity of the 6 Extra States):**
All 6 states in `extra6NonPlanar` have ZERO planar realizations across all
compatible 5-point cyclic orders (checked purely inside the Lean 4 kernel).
-/
theorem v5_extra6_nonplanar :
    extra6NonPlanar.all (fun (s3, s4, m3, m4) => !isPlanarV3V2 s3 s4 m3 m4) = true := by
  decide

/-! ## 3. Exact Correspondence with C++ `V3V2_FORBID` (222 entries) & Tightness (`FP = 0`) -/

/-- Exact 222-entry `V3V2_FORBID` table copied verbatim from `proto_v4_unsat.cpp` / `proto_v7_prod.cpp`. -/
def cppV3V2Forbid : List (Nat × Nat × Nat × Nat) :=
  [ (0,0,0,2),(0,0,0,3),(0,0,0,4),(0,0,0,5),(0,0,2,0),(0,0,2,3),(0,0,2,4),(0,0,2,7)
  , (0,0,3,0),(0,0,3,2),(0,0,3,5),(0,0,3,7),(0,0,4,0),(0,0,4,2),(0,0,4,5),(0,0,4,7)
  , (0,0,5,0),(0,0,5,3),(0,0,5,4),(0,0,5,7),(0,0,7,2),(0,0,7,3),(0,0,7,4),(0,0,7,5)
  , (0,1,0,0),(0,1,0,1),(0,1,0,6),(0,1,0,7),(0,1,2,0),(0,1,2,3),(0,1,2,4),(0,1,2,7)
  , (0,1,3,1),(0,1,3,3),(0,1,3,4),(0,1,3,6),(0,1,4,1),(0,1,4,3),(0,1,4,4),(0,1,4,6)
  , (0,1,5,0),(0,1,5,3),(0,1,5,4),(0,1,5,6),(0,1,5,7),(0,1,7,0),(0,1,7,1),(0,1,7,6),(0,1,7,7)
  , (0,2,0,0),(0,2,0,1),(0,2,0,6),(0,2,0,7),(0,2,2,1),(0,2,2,2),(0,2,2,5),(0,2,2,6)
  , (0,2,3,0),(0,2,3,2),(0,2,3,5),(0,2,3,6),(0,2,3,7),(0,2,4,0),(0,2,4,2),(0,2,4,5),(0,2,4,7)
  , (0,2,5,1),(0,2,5,2),(0,2,5,5),(0,2,5,6),(0,2,7,0),(0,2,7,1),(0,2,7,6),(0,2,7,7)
  , (1,0,0,0),(1,0,0,2),(1,0,0,5),(1,0,0,7),(1,0,1,0),(1,0,1,3),(1,0,1,4),(1,0,1,7)
  , (1,0,3,2),(1,0,3,3),(1,0,3,4),(1,0,3,5),(1,0,4,2),(1,0,4,3),(1,0,4,4),(1,0,4,5)
  , (1,0,6,0),(1,0,6,3),(1,0,6,4),(1,0,6,5),(1,0,6,7),(1,0,7,0),(1,0,7,2),(1,0,7,5),(1,0,7,7)
  , (1,1,0,1),(1,1,0,3),(1,1,0,4),(1,1,0,6),(1,1,1,0),(1,1,1,3),(1,1,1,4),(1,1,1,7)
  , (1,1,3,0),(1,1,3,1),(1,1,3,6),(1,1,3,7),(1,1,4,0),(1,1,4,1),(1,1,4,6),(1,1,4,7)
  , (1,1,6,0),(1,1,6,3),(1,1,6,4),(1,1,6,7),(1,1,7,1),(1,1,7,3),(1,1,7,4),(1,1,7,6)
  , (1,2,0,0),(1,2,0,2),(1,2,0,5),(1,2,0,7),(1,2,1,1),(1,2,1,2),(1,2,1,5),(1,2,1,6)
  , (1,2,3,0),(1,2,3,1),(1,2,3,5),(1,2,3,6),(1,2,3,7),(1,2,4,0),(1,2,4,1),(1,2,4,6),(1,2,4,7)
  , (1,2,6,1),(1,2,6,2),(1,2,6,5),(1,2,6,6),(1,2,7,0),(1,2,7,2),(1,2,7,5),(1,2,7,7)
  , (2,0,0,0),(2,0,0,3),(2,0,0,4),(2,0,0,7),(2,0,1,0),(2,0,1,2),(2,0,1,5),(2,0,1,7)
  , (2,0,2,2),(2,0,2,3),(2,0,2,4),(2,0,2,5),(2,0,5,2),(2,0,5,3),(2,0,5,4),(2,0,5,5)
  , (2,0,6,0),(2,0,6,2),(2,0,6,3),(2,0,6,5),(2,0,6,7),(2,0,7,0),(2,0,7,3),(2,0,7,4),(2,0,7,7)
  , (2,1,0,0),(2,1,0,3),(2,1,0,4),(2,1,0,7),(2,1,1,1),(2,1,1,3),(2,1,1,4),(2,1,1,6)
  , (2,1,2,0),(2,1,2,1),(2,1,2,6),(2,1,2,7),(2,1,5,0),(2,1,5,1),(2,1,5,3),(2,1,5,6),(2,1,5,7)
  , (2,1,6,1),(2,1,6,3),(2,1,6,4),(2,1,6,6),(2,1,7,0),(2,1,7,3),(2,1,7,4),(2,1,7,7)
  , (2,2,0,1),(2,2,0,2),(2,2,0,5),(2,2,0,6),(2,2,1,0),(2,2,1,2),(2,2,1,5),(2,2,1,7)
  , (2,2,2,0),(2,2,2,1),(2,2,2,6),(2,2,2,7),(2,2,5,0),(2,2,5,1),(2,2,5,6),(2,2,5,7)
  , (2,2,6,0),(2,2,6,2),(2,2,6,5),(2,2,6,7),(2,2,7,1),(2,2,7,2),(2,2,7,5),(2,2,7,6) ]

/-- Count states over `3 × 3 × 8 × 8` without deep list recursion. -/
def countStates576 (p : Fin 3 → Fin 3 → Fin 8 → Fin 8 → Bool) : Nat :=
  (List.finRange 3).foldl (fun acc1 s3 =>
    acc1 + (List.finRange 3).foldl (fun acc2 s4 =>
      acc2 + (List.finRange 8).foldl (fun acc3 m3 =>
        acc3 + (List.finRange 8).foldl (fun acc4 m4 =>
          if p s3 s4 m3 m4 then acc4 + 1 else acc4) 0) 0) 0) 0

/-- Universal check over `3 × 3 × 8 × 8` without deep list recursion. -/
def allStates576Check (p : Fin 3 → Fin 3 → Fin 8 → Fin 8 → Bool) : Bool :=
  (List.finRange 3).all fun s3 =>
    (List.finRange 3).all fun s4 =>
      (List.finRange 8).all fun m3 =>
        (List.finRange 8).all fun m4 => p s3 s4 m3 m4

set_option maxRecDepth 2000 in
/--
**Theorem 5 (Exact Bit-for-Bit Match with C++ `V3V2_FORBID` & Exact Counts):**
1. `cppV3V2Forbid` has exact length `222`.
2. Out of all `576` `(s3, s4, m3, m4)` states:
   - `252` are eliminated by `perStrandParityOk` (Theorem 2),
   - `216` more are eliminated by `sharedHubParityOk` (Theorem 3),
   - `6` more are `extra6NonPlanar` (Theorem 4),
   - and `cppV3V2Forbid` equals the exact `222 = 216 + 6` pair-level forbidden set!
-/
theorem cpp_v3v2_forbid_exact_match :
    cppV3V2Forbid.length = 222 ∧
    countStates576 (fun s3 s4 m3 m4 =>
      !(perStrandParityOk s3 m3.val && perStrandParityOk s4 m4.val)) = 252 ∧
    countStates576 (fun s3 s4 m3 m4 =>
      perStrandParityOk s3 m3.val && perStrandParityOk s4 m4.val &&
      !sharedHubParityOk s3 s4 m3.val m4.val) = 216 ∧
    allStates576Check (fun s3 s4 m3 m4 =>
      let t := (s3.val, s4.val, m3.val, m4.val)
      let inCpp := cppV3V2Forbid.contains t
      let inTheory :=
        perStrandParityOk s3 m3.val && perStrandParityOk s4 m4.val &&
        (!sharedHubParityOk s3 s4 m3.val m4.val || extra6NonPlanar.contains t)
      inCpp == inTheory) = true := by
  decide

/-- Direct CW boundary orders for `(s3, s4)` (avoids regenerating 24 permutations inside kernel WHNF). -/
def witnessOrdersForSectors (s3 s4 : Nat) : List (Nat × Nat × Nat × Nat × Nat) :=
  match s3, s4 with
  | 0, 0 => [(0, 1, 4, 2, 3), (0, 1, 4, 3, 2)]
  | 0, 1 => [(0, 1, 3, 2, 4)]
  | 0, 2 => [(0, 2, 4, 3, 1)]
  | 1, 0 => [(0, 1, 3, 4, 2)]
  | 1, 1 => [(0, 1, 2, 3, 4), (0, 1, 2, 4, 3)]
  | 1, 2 => [(0, 2, 3, 4, 1)]
  | 2, 0 => [(0, 2, 4, 1, 3)]
  | 2, 1 => [(0, 2, 3, 1, 4)]
  | _, _ => [(0, 3, 4, 1, 2), (0, 3, 4, 2, 1)]

set_option maxRecDepth 2000 in
set_option maxHeartbeats 1200000 in
/--
**Theorem 6 (Tightness / Zero False Positives):**
Every single one of the `102` surviving `(s3, s4, m3, m4)` states admits an explicit
planar disk realization (`isPlanarV3V2 = true`), proving the `474 / 576` forbidden
law is both **100% sound (`FP = 0`)** and **100% tight (`FN = 0`)** at the sector level.
-/
theorem v5_all_102_surviving_planar :
    countStates576 (fun s3 s4 m3 m4 =>
      perStrandParityOk s3 m3.val && perStrandParityOk s4 m4.val &&
      !cppV3V2Forbid.contains (s3.val, s4.val, m3.val, m4.val)) = 102 ∧
    allStates576Check (fun s3 s4 m3 m4 =>
      if perStrandParityOk s3 m3.val && perStrandParityOk s4 m4.val &&
         !cppV3V2Forbid.contains (s3.val, s4.val, m3.val, m4.val)
      then (witnessOrdersForSectors s3.val s4.val).any fun (p0, p1, p2, p3, p4) =>
             isPlanarV3V2Order p0 p1 p2 p3 p4 m3.val m4.val
      else true) = true := by
  decide

end Db666
