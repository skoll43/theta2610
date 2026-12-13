import Db666Verify.JordanBarriers

/-!
# C2TripleLaw: Formal Verification of the Alternating C₂ Triple Disk Obstructions

Proves two 100%-sound theorems used in `cegar_B1_b6_p3.cpp` for the alternating
3-vertex triples `{V6, V8, V10}` and `{V5, V7, V9}` of `C₂` inside a single disk face:
1. `barrier6_c2_triple_separation`: If vertex `Va`'s 2-arm arc has 0 crossings with
   `Vb` and 0 crossings with `Vc`, and `Va` separates `Vb` from `Vc` on the disk
   boundary, then no arm of `Vb` can meet or cross any arm of `Vc`.
2. `c2_triple_dead10_weights`, `c2_triple_dead10_nonplanar`, and
   `c2_triple_pc8_planar_witness`: Exact bit-for-bit kernel verification of the 10
   `DEAD10` crossing matrices (`pc = 9` and 9 matrices of `pc = 7`) across ALL 120
   cyclic boundary orders of `Fin 6` (with a concrete planar `pc = 8` witness proving
   non-vacuity; zero `sorry`, zero custom axioms, zero `native_decide`).
-/

namespace Db666

set_option maxRecDepth 200000
set_option maxHeartbeats 800000

/-! ## 1. Barrier 6 for Alternating C₂ Triples -/

section Barrier6Triple

variable {Point Arc : Type} (D : DiskModel Point Arc)

/--
If vertex `Va`'s simple boundary-to-boundary arc `arcA` separates boundary point `pb`
(of `Vb`) from boundary point `pc` (of `Vc`), and neither `Vb`'s path to an interior
point `x` nor `Vc`'s path to `x` crosses `arcA`, then `Vb` and `Vc` cannot meet at `x`.
-/
theorem barrier6_c2_triple_separation
    {pb pc x : Point} {arcA : Arc}
    (hsep : D.sideOf arcA pb ≠ D.sideOf arcA pc)
    (hb0 : D.crossOdd pb x arcA = false)
    (hc0 : D.crossOdd pc x arcA = false) :
    False := by
  have h1 : D.sideOf arcA pb = D.sideOf arcA x := same_side_of_zero_cross D hb0
  have h2 : D.sideOf arcA pc = D.sideOf arcA x := same_side_of_zero_cross D hc0
  exact hsep (h1.trans h2.symm)

end Barrier6Triple

/-! ## 2. Exact Bitmask & Cyclic-Order Analysis of `DEAD10` -/

/-- Exact 10 bitmasks emitted in C++ `DEAD10[10]` (9 non-adjacent pairs among 3 alternating C₂ vertices). -/
def cppDead10 : List Nat :=
  [ 0b010111111, 0b011111101, 0b101011111, 0b101111110, 0b110101111
  , 0b111010111, 0b111101011, 0b111110101, 0b111111010, 0b111111111 ]

/-- Extract bit `b` of 9-bit mask `m`. -/
def bitAt (m b : Nat) : Bool := (m / (2 ^ b)) % 2 == 1

/-- Popcount of a 9-bit mask. -/
def popcount9 (m : Nat) : Nat :=
  (List.range 9).foldl (fun acc b => acc + if bitAt m b then 1 else 0) 0

/-- Crossing parity of pair 0 (`bits 0,1,2`), pair 1 (`bits 3,4,5`), pair 2 (`bits 6,7,8`). -/
def pairOdd (m p : Nat) : Bool :=
  xor (bitAt m (3 * p)) (xor (bitAt m (3 * p + 1)) (bitAt m (3 * p + 2)))

/-- Structurally recursive insertion of `x` at every position in a list. -/
def insertAll (x : Nat) : List Nat → List (List Nat)
  | [] => [[x]]
  | y :: ys => (x :: y :: ys) :: (insertAll x ys).map (y :: ·)

/-- Structurally recursive generation of all permutations of a list. -/
def permsOf : List Nat → List (List Nat)
  | [] => [[]]
  | x :: xs => (permsOf xs).flatMap (insertAll x)

/-- All `5! = 120` cyclic orders of `0..5` with arm `0` fixed at index `0`. -/
def allCyclicOrders6 : List (List Nat) :=
  (permsOf [1, 2, 3, 4, 5]).map (0 :: ·)

/-- Position of `x` in list `xs`. -/
def posIn (xs : List Nat) (x : Nat) : Nat :=
  match xs.idxOf? x with
  | some i => i
  | none => 0

/-- Whether chord `(a, b)` and chord `(c, d)` strictly interleave in cyclic order `0..5`. -/
def interleave6 (a b c d : Nat) : Bool :=
  let lo := if a < b then a else b
  let hi := if a < b then b else a
  let cIn := lo < c && c < hi
  let dIn := lo < d && d < hi
  cIn != dIn

/-- Exact Jordan-parity compatibility of 9-bit mask `m` with cyclic boundary order `ord`. -/
def parityCompat6 (m : Nat) (ord : List Nat) : Bool :=
  let p0 := posIn ord 0; let p1 := posIn ord 1
  let p2 := posIn ord 2; let p3 := posIn ord 3
  let p4 := posIn ord 4; let p5 := posIn ord 5
  (interleave6 p0 p1 p2 p3 == pairOdd m 0) &&
  (interleave6 p2 p3 p4 p5 == pairOdd m 1) &&
  (interleave6 p4 p5 p0 p1 == pairOdd m 2)

/-- `cppDead10` consists of exactly 1 mask of weight 9 and 9 masks of weight 7. -/
theorem c2_triple_dead10_weights :
    cppDead10.length = 10 ∧
    (cppDead10.filter (fun m => popcount9 m == 9)).length = 1 ∧
    (cppDead10.filter (fun m => popcount9 m == 7)).length = 9 := by
  decide

/-- `allCyclicOrders6` enumerates all `5! = 120` cyclic orders of `0..5`. -/
theorem c2_triple_cyclic_orders_count :
    allCyclicOrders6.length = 120 := by
  decide

/-! ## 3. Exact Kernel-Verified Non-Planarity of `DEAD10` Across All 120 Cyclic Orders -/

/-- The 9 non-adjacent arm pairs matching `classify_c2_triple.cpp` and `DEAD10`. -/
def triplePairs : Array (Nat × Nat) :=
  #[ (0, 2), (0, 3), (1, 3)
   , (2, 4), (2, 5), (3, 5)
   , (4, 0), (4, 1), (5, 1) ]

/-- Symmetric crossing adjacency between strands `s1, s2 : Nat` under 9-bit mask `m`. -/
def maskCrosses (m s1 s2 : Nat) : Bool :=
  (List.range 9).any fun b =>
    bitAt m b &&
    let (u, v) := triplePairs[b]!
    (u == s1 && v == s2) || (u == s2 && v == s1)

/-- Compact combinatorial map for a 6-boundary-point disk (`sigma` + `dartS`). -/
structure CombDisk6 where
  sigma : Array Nat
  dartS : Array Int
  deriving BEq

/-- Predecessor of `d` in `sigma` (bounded by `sigma.size`). -/
def prevSigmaAux (sig : Array Nat) (target cur fuel : Nat) : Nat :=
  match fuel with
  | 0 => cur
  | fuel' + 1 =>
    let nxt := sig[cur]!
    if nxt == target then cur else prevSigmaAux sig target nxt fuel'

def CombDisk6.prevSigma (dm : CombDisk6) (d : Nat) : Nat :=
  prevSigmaAux dm.sigma d d dm.sigma.size

/-- Face cycle starting at `startD` via `d ↦ sigma[d ^^^ 1]`. -/
def faceCycleAux (sig : Array Nat) (startD cur fuel : Nat) (acc : List Nat) : List Nat :=
  match fuel with
  | 0 => acc
  | fuel' + 1 =>
    let acc' := cur :: acc
    let nxt := sig[cur ^^^ 1]!
    if nxt == startD then acc' else faceCycleAux sig startD nxt fuel' acc'

def CombDisk6.faceCycle (dm : CombDisk6) (startD : Nat) : List Nat :=
  faceCycleAux dm.sigma startD startD dm.sigma.size []

/-- Initialize the 6-vertex boundary disk (`0..5` CW, darts `2*i` bound inner face). -/
def initDisk6 : CombDisk6 :=
  let sig := Array.ofFn (n := 12) fun i =>
    let k := i.val
    if k % 2 == 0 then
      let v := k / 2
      2 * ((v + 5) % 6) + 1
    else
      let v := k / 2
      2 * ((v + 1) % 6)
  { sigma := sig, dartS := Array.replicate 12 (-1) }

/-- Attach a new stub of strand `sId` strictly before `dAtU`. -/
def CombDisk6.attachStub (dm : CombDisk6) (dAtU : Nat) (sId : Int) : CombDisk6 × Nat :=
  let a := dm.sigma.size
  let b := a + 1
  let p := dm.prevSigma dAtU
  let sig := ((dm.sigma.push dAtU).push b).set! p a
  let ds := (dm.dartS.push sId).push sId
  ({ sigma := sig, dartS := ds }, b)

/-- Cross dart `d` with tip `tTip` of strand `sId`, updating `targetTrack` if needed. -/
def CombDisk6.crossDart (dm : CombDisk6) (tTip d : Nat) (sId : Int) (targetTrack : Int) :
    CombDisk6 × Nat × Int :=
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

/-- Close `tTip` into corner before `dAtV`. -/
def CombDisk6.closeTip (dm : CombDisk6) (tTip dAtV : Nat) : CombDisk6 :=
  let p := dm.prevSigma dAtV
  { dm with sigma := (dm.sigma.set! p tTip).set! tTip dAtV }

/-- List all darts around the vertex of `startD` in `sigma`. -/
def vertCycleAux (sig : Array Nat) (startD cur fuel : Nat) (acc : List Nat) : List Nat :=
  match fuel with
  | 0 => acc
  | fuel' + 1 =>
    let acc' := cur :: acc
    let nxt := sig[cur]!
    if nxt == startD then acc' else vertCycleAux sig startD nxt fuel' acc'

/-- Route a single strand from `tTip` crossing exactly the strands in `reqMask` (bitmask over `0..5`). -/
def routeStrand (dm : CombDisk6) (tTip : Nat) (sId : Int) (reqMask : Nat)
    (targetV : Int) (fuel : Nat) : List (CombDisk6 × Int) :=
  match fuel with
  | 0 => []
  | fuel' + 1 =>
    if reqMask == 0 then
      if targetV < 0 then [(dm, Int.ofNat tTip)]
      else
        let tv := targetV.toNat
        let fcyc := dm.faceCycle tTip
        let vcyc := vertCycleAux dm.sigma tv tv dm.sigma.size []
        vcyc.filterMap fun d =>
          if fcyc.contains d then some (dm.closeTip tTip d, targetV) else none
    else
      let fcyc := dm.faceCycle tTip
      fcyc.flatMap fun d =>
        let sd := dm.dartS[d]!
        if sd >= 0 then
          let sdn := sd.toNat
          if (reqMask / (2 ^ sdn)) % 2 == 1 then
            let (nm, ntip, ntr) := dm.crossDart tTip d sId targetV
            routeStrand nm ntip sId (reqMask - 2 ^ sdn) ntr fuel'
          else []
        else []

/-- Required crossing bitmask of strand `s` against already-inserted strands `< s`. -/
def reqPrevMask (m s : Nat) : Nat :=
  (List.range s).foldl (fun acc prev => acc + if maskCrosses m s prev then 2 ^ prev else 0) 0

/-- Exact 3-vertex disk planarity check for `(m, ord)` inserting `V0=(0,1)`, `V1=(2,3)`, `V2=(4,5)`. -/
def isPlanarTriple6 (m : Nat) (ord : List Nat) : Bool :=
  if !parityCompat6 m ord then false
  else
    let bDart (arm : Nat) := 2 * posIn ord arm
    let (dm0, tip0) := initDisk6.attachStub (bDart 0) 0
    let (dm1, tip1) := dm0.attachStub (bDart 1) 1
    let dmV0 := dm1.closeTip tip1 tip0
    let (dm2, tip2) := dmV0.attachStub (bDart 2) 2
    let st2 := routeStrand dm2 tip2 2 (reqPrevMask m 2) (-1) 4
    st2.any fun (dmA, v1Dart) =>
      let (dm3, tip3) := dmA.attachStub (bDart 3) 3
      let st3 := routeStrand dm3 tip3 3 (reqPrevMask m 3) v1Dart 4
      st3.any fun (dmB, _) =>
        let (dm4, tip4) := dmB.attachStub (bDart 4) 4
        let st4 := routeStrand dm4 tip4 4 (reqPrevMask m 4) (-1) 6
        st4.any fun (dmC, v2Dart) =>
          let (dm5, tip5) := dmC.attachStub (bDart 5) 5
          let st5 := routeStrand dm5 tip5 5 (reqPrevMask m 5) v2Dart 6
          !st5.isEmpty

/-- Per-mask check across all 120 cyclic orders of `Fin 6`. -/
def maskNonPlanarAll120 (m : Nat) : Bool :=
  allCyclicOrders6.all (fun ord => !isPlanarTriple6 m ord)

theorem dead10_0_nonplanar : maskNonPlanarAll120 0b010111111 = true := by decide
theorem dead10_1_nonplanar : maskNonPlanarAll120 0b011111101 = true := by decide
theorem dead10_2_nonplanar : maskNonPlanarAll120 0b101011111 = true := by decide
theorem dead10_3_nonplanar : maskNonPlanarAll120 0b101111110 = true := by decide
theorem dead10_4_nonplanar : maskNonPlanarAll120 0b110101111 = true := by decide
theorem dead10_5_nonplanar : maskNonPlanarAll120 0b111010111 = true := by decide
theorem dead10_6_nonplanar : maskNonPlanarAll120 0b111101011 = true := by decide
theorem dead10_7_nonplanar : maskNonPlanarAll120 0b111110101 = true := by decide
theorem dead10_8_nonplanar : maskNonPlanarAll120 0b111111010 = true := by decide
theorem dead10_9_nonplanar : maskNonPlanarAll120 0b111111111 = true := by decide

/--
Main theorem: NONE of the 10 `DEAD10` crossing matrices admits a planar 3-vertex disk
embedding under ANY of the 120 cyclic boundary orders of `Fin 6`.
-/
theorem c2_triple_dead10_nonplanar :
    cppDead10.all maskNonPlanarAll120 = true := by
  simp only [cppDead10, List.all_cons, List.all_nil, Bool.and_true,
    dead10_0_nonplanar, dead10_1_nonplanar, dead10_2_nonplanar, dead10_3_nonplanar,
    dead10_4_nonplanar, dead10_5_nonplanar, dead10_6_nonplanar, dead10_7_nonplanar,
    dead10_8_nonplanar, dead10_9_nonplanar]

/--
Non-vacuity witness: a `pc = 8` crossing matrix (`0b011111111`, missing only `(5,1)`)
DOES admit a planar 3-vertex disk embedding under `isPlanarTriple6`.
-/
theorem c2_triple_pc8_planar_witness :
    allCyclicOrders6.any (fun ord => isPlanarTriple6 0b011111111 ord) = true := by
  decide



/-! ## 4. Formal Verification of Law A (Nested Disjoint Vertex) & Law B (1-Crossing Region Exit) -/

/--
**Law A (Barrier 7: Nested Disjoint Vertex Arm-Separation)** in `DiskModel`:
If vertex `Va` (`arcA`) has 0 crossings with `Vb`, keeping `Vb` on side `sb` of `arcA`,
and arm `x` of `Vc` starts at boundary point `px` on the opposite side `!sb` of `arcA`
without crossing `arcA`, then `x` cannot meet or cross `Vb` at any interior point `y`.
-/
theorem lawA_nested_disjoint_vertex_arm
    {Point Arc : Type} (D : DiskModel Point Arc)
    {px py y : Point} {arcA : Arc} {sb : Bool}
    (hb_side : D.sideOf arcA py = sb)
    (hx_opp : D.sideOf arcA px = !sb)
    (hy_b : D.crossOdd py y arcA = false)
    (hx_0 : D.crossOdd px y arcA = false) :
    False := by
  have h1 : D.sideOf arcA py = D.sideOf arcA y := same_side_of_zero_cross D hy_b
  have h2 : D.sideOf arcA px = D.sideOf arcA y := same_side_of_zero_cross D hx_0
  have h3 : sb = !sb := hb_side.symm.trans (h1.trans (h2.symm.trans hx_opp))
  cases sb <;> exact Bool.noConfusion h3

/--
**Law B (1-Crossing Region Exit)** in `DiskModel`:
When two curves `Va, Vb` cross once, their primary crossing segments form a separating
cut `regWall` isolating region `R(ac, bc)` (side `sReg`) from the free segments `af, bf`
(side `!sReg`). Any arm `x` starting inside `R(ac, bc)` (`D.sideOf regWall px = sReg`)
without crossing `regWall` (`D.crossOdd px y regWall = false`) cannot reach any point
`y` on `af` or `bf` (`D.sideOf regWall y = !sReg`).
-/
theorem lawB_one_cross_region_exit
    {Point Arc : Type} (D : DiskModel Point Arc)
    {px y : Point} {regWall : Arc} {sReg : Bool}
    (hx_reg : D.sideOf regWall px = sReg)
    (hy_out : D.sideOf regWall y = !sReg)
    (hx_0 : D.crossOdd px y regWall = false) :
    False := by
  have h1 : D.sideOf regWall px = D.sideOf regWall y := same_side_of_zero_cross D hx_0
  have h2 : sReg = !sReg := hx_reg.symm.trans (h1.trans hy_out)
  cases sReg <;> exact Bool.noConfusion h2

/-- Kernel check of the exact `[0,1,1 #1]` (`024315`, `(2,5)(4,0)`) and `[1,1,1 #1]` (`024135`, `(0,3)(2,5)(4,0)`) witnesses. -/
theorem lawA_and_lawB_concrete_witnesses_nonplanar :
    !isPlanarTriple6 0b001010000 [0, 2, 4, 3, 1, 5] &&
    !isPlanarTriple6 0b001010010 [0, 2, 4, 1, 3, 5] = true := by
  decide

end Db666
