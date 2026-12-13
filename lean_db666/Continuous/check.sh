#!/usr/bin/env bash
# Compile only the local continuous layer, using an existing Mathlib checkout.
set -euo pipefail
if [[ $# -lt 1 || $# -gt 2 || ( $# -eq 2 && $2 != --replay ) ]]
then
  echo 'Uso: bash Continuous/check.sh /ruta/a/mathlib4 [--replay]' >&2
  exit 2
fi

project=$(cd "$(dirname "$0")/.." && pwd)
mathlib=$(cd "$1" && pwd)
cd "$project"
if ! cmp -s lean-toolchain "$mathlib/lean-toolchain"
then
  echo 'El proyecto y Mathlib requieren la misma versión de Lean.' >&2
  exit 1
fi
if [[ ! -f .lake/build/lib/lean/Db666Verify/D2ThetaRotation.olean ||
      ! -f .lake/build/lib/lean/Db666Verify/NonVacuityWitness.olean ]]
then
  echo 'Compila antes el núcleo con lake --no-ansi --wfail build.' >&2
  exit 1
fi
math_path=$(cd "$mathlib" && lake env printenv LEAN_PATH)
out="$project/.lake/d2"
mkdir -p "$out"
export LEAN_PATH="$out:$project/.lake/build/lib/lean:$math_path"
modules=(
  ContinuousCrossingOrder D2SimplePath D2Inversion D2Rectangle D2Disk
  D2Perimeter D2StretchConnected D2Collar D2Radial D2Proper D2Slices
  D2Ranks D2Mode D2Components D2Queries D2Adapted D2Straight D2Eight
  D2PortLimit D2CornerPorts D2Locations D2BankOrder D2Ordered
  D2Scale D2Shear D2NoSeams D2Normalize D2Unique
  D2TimeOrder D2BankContact D2Switch D2Alternates D2SignExtension
  D2Frames D2Signed D2Reflection D2Coherence
  D2CapOrder D2RayRotation D2VertexRay D2Terminal D2HubOrder
  D2HubStar D2CapStar D2Stars D2Rotations D2ThetaRead D2Prefix
  D2Hinge D2Word D2WordCross D2Cyclic D2CyclicWord D2LinearCross
  D2Polyline D2PolyGerm D2FiniteImage D2Planar D2PolygonCross
  D2TerminalChord D2AxisVectors D2PolygonStars D2PolygonTheta
  D2HingeGraph D2Projected D2Retiming D2Monotone
  D2OneMove D2Subdivision D2Reblock D2ReblockCross D2CommonRefinement
  D2Mesh D2Planarization
  D2Spine D2ContactWindows D2StarDistance D2PolylineStar D2BandRise
  D2BandLevel D2Localized D2Tube D2MetricBand
  D2Capsule D2CapsuleInside D2ChainNodes D2Gauge D2RadialFactor
  D2RayHomeo D2Glue D2ChainDisk D2BandBoundary D2TubeDisk
  D2DirectBand D2AdaptedWindows D2BandOrder D2BandOrdAlong
  D2BandSigns D2BandStars D2BandReadings
  D2BandCorners D2BandIsotopy D2Branch D2PlaneZ D2TurnSign
  D2ShrinkFan D2TripodTurn D2RayTurn D2TripodGerm
  D2BandFibers D2SpineChords D2BandBanks D2BandChart D2Walk
  D2ThetaCorners D2PortKey D2BandTripod D2CrossPort D2ClockAngle
  D2TerminalPort D2TripodBoundary D2EightArcs D2Unwrap D2ClockCurve
  D2PortCode
  D2SlotCuts D2PortArc D2PortLiterals D2MedianOrder D2CyclicPorts
  D2PortTour D2PortCoverage D2SlotCycle D2PortAgreement D2PaddedPorts
  D2MarkedTheta
  D2FiniteCounterexample D2SphereChart D2ContinuousMesh D2Redraw
  D2ArcSystem D2FineMesh D2Tubes D2Assembly D2OpenArc D2Splice D2GapPolygon
  D2RadialCuts D2RadialPiece D2RadialMeet D2Rays
  D2TurnStable D2SystemTurns D2Approximation
  D2GermBlocks D2GermPoles D2SystemPoles D2LocalFan D2SystemFans D2PlaneSystem
  D2FanSpin D2FanRays D2FanMap
  D2StraightFan D2Flatten D2Regularization D2RegularTheta D2CrossingArms D2Parabola
  D2TurnSignBridge D2ContinuousPrimary D2ConcreteSphere
  D2GraphHomeo D2AxesChart D2FlipTurn D2RetimedTurn D2RotatedAxes D2ArmPair
  D2FanTurns D2ConcreteTheta
  D2Facing D2FacingPorts D2ChordPath D2EncounterFields D2ContactPort
  D2EndpointRanks D2ChordGates D2ChordInputs D2ChordBatch D2ChordReading
  D2ChordAllocation D2ChordTables D2ChordEncoding D2ChordTheta
  D2OpenChord D2MeetCases D2MeetInputs D2MeetOrder D2MeetGates D2MeetCache
  D2MeetReading D2MeetBatch D2MeetAllocation D2MeetTransport
  D2MeetBlocks D2MeetCompilation D2MeetTheta
  D2FirstPort D2FirstOrder D2FirstLeg D2FirstLegPort
  D2FirstCall D2FirstCache D2FirstBatch D2FirstAllocation D2FirstReading
  D2FirstCallers D2FirstBlocks D2FirstPairs D2FirstCompilation
  D2FirstConsumer D2FirstTheta
  D2SecondPort D2SecondOrder D2SecondLeg D2SecondLegPort
  D2SecondCall D2SecondCache D2SecondBatch D2SecondAllocation D2SecondReading
  D2SecondCallers D2SecondBlocks D2SecondPairs D2SecondCompilation
  D2SecondConsumer D2SecondTheta
  D2ReciprocalTurn D2ExteriorTurn D2DisjointExterior D2DisjointTripods
  D2PairPaths D2PairCrossRays D2PairCross D2PairSides
  D2PairGates D2PairXNOR D2PairStep D2PairTrace D2PairMeets D2PairBanks D2PairBounds
  D2PairInput D2PairQueries D2PairSolve D2PairLoop D2PairFamily D2PairCompilation D2PairTheta
  KContact KChart KLegTime KPort KSublevel KSeparate
  KAdapted KTripod KRotation KWalk KCompare KStarUse KKey KKeyOrder
  KBank KCap KTies KMedian KMeets
  KCache KIds KStarBatch KReading KArc KTheta
  KChord KDisjoint KEvents KZero
  KThetaTurn KLoop KTravel KTimes KDirections KBranches KSwitch KEnds
  KMeetings KPairRead KPairSyntax KFamily KAsk KInitial KArcStep
  KPairBounds KPairMatch KJobs KJobCounts KRun
  KIdentity KBalance KEncoding
  SphereTransport SphereEulerArray SphereEuler SphereReverse SphereNormalize
  SphereMirror SpherePoleChoice SphereCut SphereTurnTransfer SphereParity
  SphereCells SphereRect SphereHits SphereBanks SphereGrid SphereCount SphereForced
  SphereAlternating SpherePullback SphereOriented SphereBridge SphereRealization
  SphereReduction SphereRepresentative SphereLayout
  K13Base K13Positions K13Ports K13Chords K13Ranks K13ChordRead
  K13Legs K13Distinct K13Equation K13Ops K13Pool K13Compile K13Program
  K13Prefix K13Extend K13Projection K13Inject K13Times K13Reading
  K13Spots K13Values K13Trim K13Window K13TrimPort K13Exterior
  K13Segment K13Hit K13Omitted K13Owner K13Endpoint
  K13Solution K13Sphere K13Counts
  R3Base R3Requests R3Gates R3Count R3Prefix R3Flip R3Descent R3Match
  R3Connected R3Gaps R3Residual R3Loop R3Jordan R3Face R3Sphere
  R3Template R3Glue R3Patch R3PatchTimes R3PatchOrder
  R3Outside R3InsideTurn R3Inside R3Replacement R3Minimum
  R3Boundary R3Center R3Collar R3Pole R3Disk R3Rechart R3SixEnds R3Nested R3Marked
  R3Site R3SiteContacts R3ExteriorAxes R3SiteAxes R3Construction R3ArcMatch R3TailMatch R3Local R3LocalMinimum
  R3BoundedSide R3BoundaryMap R3OriginalSides R3ModelSides R3ModelFace R3Alignment R3Extensions
  R3AxisClock R3Squeeze R3StraightModel R3PlaneAxes R3Fill
  R3GlueThree R3HalfSide R3SquareFrame R3Strip R3Wedge
  R3Window R3Corners R3SideTest R3StripMark R3WedgePatch
  R3WindowSite R3CornerChart R3OpenSides R3StripBoundary R3Compress
  R3FitWindow R3CornerSupport R3HalfPatch R3Simultaneous R3FramedAlignment
  R3Realization R3Straightening
  SymGraph SymArc SymDrawing SymCross SymPole
  SymTurns SymAction SymClauses SymPrefix SymChoice
  SymRepresentative SymCertificates SymPair TIntervals
  TShape TTrace TFlip TJordan TVertex
  TEvents TContacts TGraphs TSeparation TPath
  TColors TStability TDatabase TCoreData TCore
  LRup LInput LPack LStar LDTwo LBase LDirect
  LSix LSparse LShort LPair L18 L21 L22
  L36 L40 L41 L48 L53 L55 L58
  L59 L61 L64 L76 L77 L79 L80
  L83 L102 L106 L107 L108 L111 L124
  L125 L126 L127 L130 L151 L248 L262
  LBatch
  LGeometry LRows LSpan LProjection LDPosDefs LDPos00
  LDPos01 LDPos02 LDPos03 LDPos04 LDPos05 LDPos06
  LDPos07 LDPos08 LDPos09 LDPos10 LDPos11 LDPos12
  LDPos13 LDPos14 LDPos15 LDPos16 LDPos17 LDPos18
  LDPos19 LDPos20 LDPos LClawId LOPos LClawOps
  LClawRead LClawCheck LClawSignals LClawData LClaw LIndexed
  LRefs LParts LKPosCache LKPosKernel LPrimary LKPosQuick
  LKPos00 LKPos01 LKPos02 LKPos03 LKPos04 LKPos05
  LKPos06 LKPos07 LKPos08 LKPos09 LKPos10 LKPos11
  LKPos12 LKPos13 LKPos14 LKPos15 LKPos16 LKPos17
  LKPos LTransfer LCounts LBridge
  QSegment QSeed QOrigin QO QKBase QK00
  QK01 QK02 QK03 QK04 QK05 QK06
  QK07 QK08 QK09 QK10 QK11 QK12
  QK13 QK14 QK15 QK16 QK17 QK
  QDQuick QD00 QD01 QD02 QD03 QD04
  QD05 QD06 QD07 QD08 QD09 QD10
  QD11 QD12 QD13 QD14 QD15 QD16
  QD17 QD18 QD19 QD20 QD QClawSignals
  QClawData QClaw QTriFast QTri QModel QFrontier
  QStep00 QStep01 QStep02 QStep03 QStep04 QStep05
  QStep06 QStep07 QStep08 QStep09 QStep10 QProof
  QAfter
  WSource WHolds WSeed WOrigin WO WK00
  WK01 WK02 WK03 WK04 WK05 WK06
  WK07 WK08 WK09 WK10 WK11 WK12
  WK13 WK14 WK15 WK16 WK17 WK
  WD00 WD01 WD02 WD03 WD04 WD05
  WD06 WD07 WD08 WD09 WD10 WD11
  WD12 WD13 WD14 WD15 WD16 WD17
  WD18 WD19 WD20 WD WClawSignals WClawData
  WClaw WTri WModel WFrontier WHistory WStep00
  WStep01 WStep02 WStep03 WStep04 WStep05 WStep06
  WStep07 WStep08 WStep09 WStep10 WStep11 WStep12
  WStep13 WStep14 WStep15 WStep16 WStep17 WStep18
  WStep19 WStep20 WStep21 WStep22 WStep23 WStep24
  WStep25 WStep26 WStep27 WProof WAfter
  BPacking BData BForward BReverse BSeparation BMinimum BPair
  CReuse C26Seed C26Origin C26O C26K00 C26K01
  C26K02 C26K03 C26K04 C26K05 C26K06 C26K07
  C26K08 C26K09 C26K10 C26K11 C26K12 C26K13
  C26K14 C26K15 C26K16 C26K17 C26K C26D00
  C26D01 C26D02 C26D03 C26D04 C26D05 C26D06
  C26D07 C26D08 C26D09 C26D10 C26D11 C26D12
  C26D13 C26D14 C26D15 C26D16 C26D17 C26D18
  C26D19 C26D20 C26D C26ClawSignals C26ClawData C26Claw
  C26Tri C26Model C26Frontier C26Targets C26Database C26History
  C26Step00 C26Step01 C26Step02 C26Step03 C26Step04 C26Step05
  C26Step06 C26Step07 C26Step08 C26Step09 C26Step10 C26Step11
  C26Step12 C26Step13 C26Step14 C26Step15 C26Step16 C26Step17
  C26Step18 C26Step19 C26Step20 C26Step21 C26Step22 C26Step23
  C26Step24 C26Step25 C26Step26 C26Step27 C26Step28 C26Step29
  C26Step30 C26Step31 C26Step32 C26Step33 C26Step34 C26Proof
  C26After
  D2Audit
)
# Kernel reduction of the larger certificates uses a deeper stack.
if [[ $(ulimit -s) != unlimited ]] && (( $(ulimit -s) < 65536 )); then
  ulimit -s 65536
fi
for m in "${modules[@]}"
do
  echo "Lean $m"
  jobs=2
  if [[ $m == L* || $m == Q* || $m == W* ]]; then jobs=1; fi
  lean -j"$jobs" -DwarningAsError=true --root=Continuous -o "$out/$m.olean" "Continuous/$m.lean"
done
lean -j2 -DwarningAsError=true --root=tests tests/CheckD2Geometry.lean
lean -j2 -DwarningAsError=true --root=tests tests/CheckD2Polygon.lean
lean -j2 -DwarningAsError=true --root=tests tests/CheckD2Bands.lean
lean -j2 -DwarningAsError=true --root=tests tests/CheckD2Ports.lean
lean -j2 -DwarningAsError=true --root=tests tests/CheckD2Regularization.lean
lean -j2 -DwarningAsError=true --root=tests tests/CheckD2ChordGeometry.lean
lean -j2 -DwarningAsError=true --root=tests tests/CheckD2MeetGeometry.lean
lean -j2 -DwarningAsError=true --root=tests tests/CheckD2FirstGeometry.lean
lean -j2 -DwarningAsError=true --root=tests tests/CheckD2SecondGeometry.lean
lean -j2 -DwarningAsError=true --root=tests tests/CheckD2PairGeometry.lean
lean -j2 -DwarningAsError=true --root=tests tests/CheckKGeometry.lean
lean -j2 -DwarningAsError=true --root=tests tests/CheckKSigns.lean
lean -j2 -DwarningAsError=true --root=tests tests/CheckSphere.lean
lean -j2 -DwarningAsError=true --root=tests tests/CheckK13Geometry.lean
lean -j2 -DwarningAsError=true --root=tests tests/CheckR3Geometry.lean
lean -j2 -DwarningAsError=true --root=tests tests/CheckR3Square.lean
lean -j2 -DwarningAsError=true --root=tests tests/CheckR3Realization.lean
lean -j2 -DwarningAsError=true --root=tests tests/CheckSymGeometry.lean
lean -j2 -DwarningAsError=true --root=tests tests/CheckTGeometry.lean
lean -j1 -DwarningAsError=true --root=tests tests/CheckLProofs.lean
lean -j1 -DwarningAsError=true --root=tests tests/CheckLBridge.lean
lean -j1 -DwarningAsError=true --root=tests tests/CheckQSegments.lean
lean -j1 -DwarningAsError=true --root=tests tests/CheckWHolds.lean
lean -j1 -DwarningAsError=true --root=tests tests/CheckWLocal.lean
lean -j1 -DwarningAsError=true --root=tests --run tests/CheckWIndex.lean tests/audit-23/pendientes.csv
lean -j1 -DwarningAsError=true --root=tests --run tests/CheckQIndex.lean tests/audit-277/pendientes.csv
lean -j1 -DwarningAsError=true --root=tests tests/CheckC26Local.lean
lean -j1 -DwarningAsError=true --root=tests tests/CheckC26Reuse.lean
lean -j1 -DwarningAsError=true --root=tests --run tests/CheckC26Index.lean tests/audit-26/{pendientes,bloques}.csv
if [[ -n ${D2_FIELDS:-} ]]
then
  lean -j2 -DwarningAsError=true --root=tests --run tests/CheckD2Tables.lean "$D2_FIELDS"
fi
if [[ -n ${D2_MEETS:-} ]]
then
  lean -j2 -DwarningAsError=true --root=tests --run tests/CheckD2Meets.lean \
    "$D2_MEETS" "${D2_FIELDS:?D2_MEETS requiere la traza D2_FIELDS}"
fi
if [[ -n ${D2_ARC1:-} ]]
then
  lean -j2 -DwarningAsError=true --root=tests --run tests/CheckD2Arc1.lean \
    "$D2_ARC1" "${D2_MEETS:?D2_ARC1 requiere la traza D2_MEETS}"
fi
if [[ -n ${D2_ARC2:-} ]]
then
  lean -j2 -DwarningAsError=true --root=tests --run tests/CheckD2Arc2.lean \
    "$D2_ARC2" "${D2_ARC1:?D2_ARC2 requiere la traza D2_ARC1}" \
    "${D2_MEETS:?D2_ARC2 requiere la traza D2_MEETS}"
fi
if [[ -n ${D2_PAIRS:-} ]]
then
  lean -j2 -DwarningAsError=true --root=tests --run tests/CheckD2Pairs.lean "$D2_PAIRS"
fi
if [[ -n ${K_PORTS:-} ]]
then
  lean -j2 -DwarningAsError=true --root=tests --run tests/CheckKPorts.lean "$K_PORTS"
fi
if [[ -n ${K_DIMACS:-} ]]
then
  lean -j2 -DwarningAsError=true --root=tests --run tests/CheckKProjection.lean \
    "${K_PORTS:?K_DIMACS requiere la traza K_PORTS}" "$K_DIMACS" "$out/projection.cnf"
fi
if [[ -n ${K_PAIRS:-} ]]
then
  lean -j2 -DwarningAsError=true --root=tests --run tests/CheckKPairs.lean "$K_PAIRS"
fi
if [[ -n ${K_PREFIX:-} ]]
then
  lean -j2 -DwarningAsError=true --root=tests --run tests/CheckKPrefix.lean "$K_PREFIX" "$out/prefix.cnf"
  lean -j2 -DwarningAsError=true --root=tests --run tests/CheckSphereLayout.lean "$K_PREFIX"
fi
if [[ -n ${K13_PREFIX:-} ]]
then
  if [[ $(ulimit -s) != unlimited ]] && (( $(ulimit -s) < 65536 ))
  then
    ulimit -s 65536
  fi
  lean -j2 -DwarningAsError=true --root=tests --run tests/CheckK13.lean "$K13_PREFIX" "$out/k13.cnf"
  lean -j2 -DwarningAsError=true --root=tests --run tests/CheckK13Layout.lean "$K13_PREFIX"
  python3 -B tests/check_k13.py tests/theta2610 --lean "$out/k13.cnf"
fi
if [[ -n ${R3_PREFIX:-} ]]
then
  if [[ $(ulimit -s) != unlimited ]] && (( $(ulimit -s) < 65536 ))
  then
    ulimit -s 65536
  fi
  lean -j2 -DwarningAsError=true --root=tests --run tests/CheckR3.lean "$R3_PREFIX" "$out/r3.cnf"
  python3 -B tests/check_r3.py tests/theta2610 --lean "$out/r3.cnf"
fi
if [[ -n ${SYM_PREFIX:-} ]]
then
  if [[ $(ulimit -s) != unlimited ]] && (( $(ulimit -s) < 65536 ))
  then
    ulimit -s 65536
  fi
  lean -j2 -DwarningAsError=true --root=tests --run tests/CheckSymmetry.lean "$SYM_PREFIX" "$out/rot1.cnf"
  python3 -B tests/check_symmetry.py tests/theta2610 --lean "$out/rot1.cnf"
  python3 -B tests/check_rot1_manifest.py tests/theta2610/rot1 --lean "$out/rot1.cnf" --out "$out/rot1-with-cuts.cnf"
  python3 -B tests/check_rot1_certificates.py "$out/rot1-with-cuts.cnf"
  lean -j2 -DwarningAsError=true --root=tests --run tests/CheckRot1.lean "$out/rot1-with-cuts.cnf" tests/theta2610/rot1/leaf_0.lrat
  bash tests/check_triangle.sh "$out/rot1-with-cuts.cnf"
  bash tests/check_lrat_batch.sh "$out/rot1-with-cuts.cnf"
  bash tests/check_rot1_rows.sh "$out/rot1-with-cuts.cnf"
  bash tests/check_277.sh "$out/rot1-with-cuts.cnf"
  bash tests/check_23.sh "$out/rot1-with-cuts.cnf"
  bash tests/check_blocks.sh "$out/rot1-with-cuts.cnf"
  bash tests/check_26.sh "$out/rot1-with-cuts.cnf"
  lean -j1 -DwarningAsError=true --root=tests --run tests/CheckC26Local.lean "$out/rot1-with-cuts.cnf"
  lean -j1 -DwarningAsError=true --root=tests --run tests/CheckWLocal.lean "$out/rot1-with-cuts.cnf"
fi
if [[ ${2-} == --replay ]]
then
  # One module per process keeps the memory cost of Mathlib imports bounded.
  if [[ $(ulimit -s) != unlimited ]] && (( $(ulimit -s) < 65536 ))
  then
    ulimit -s 65536
  fi
  for m in "${modules[@]}"
  do
    LEAN_NUM_THREADS=1 leanchecker -v "$m"
  done
fi
echo "OK · ${#modules[@]} módulos continuos"
