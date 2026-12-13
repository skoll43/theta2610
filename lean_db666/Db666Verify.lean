import Db666Verify.C2TripleLaw
import Db666Verify.D2Incidence
import Db666Verify.D2Bands
import Db666Verify.D2Corners
import Db666Verify.D2Boundary
import Db666Verify.D2Orientation
import Db666Verify.D2ThetaRotation
import Db666Verify.TriangleLaw
import Db666Verify.DiskTopology
import Db666Verify.JordanBarriers
import Db666Verify.EulerTwoCrossing
import Db666Verify.SeedAudit
import Db666Verify.V5SectorLaw
import Db666Verify.Orbit8Partition
import Db666Verify.ThrackleGraph
import Db666Verify.RupCertVerify
import Db666Verify.LratVerify
import Db666Verify.SatEncodingSoundness
import Db666Verify.CombMapInvariants
import Db666Verify.GlobalTheorem
import Db666Verify.SatGraphBridge
import Db666Verify.CegarCutSoundness
import Db666Verify.RealLeafLratCert
import Db666Verify.WalkEnumCompleteness
import Db666Verify.SymmetryReduction
import Db666Verify.RealStage2CegarCert
import Db666Verify.DiskOracleSoundness
import Db666Verify.LratCli
import Db666Verify.SubgraphMonotonicity
import Db666Verify.TopologicalCutLaws
import Db666Verify.ThrackleDefinition
import Db666Verify.PlanarMapTheory
import Db666Verify.FaceDiskDecomposition
import Db666Verify.ThrackleGlobalBridge
import Db666Verify.ThrackleConwayBounds
import Db666Verify.Theorem5SubdiskStrip
import Db666Verify.Theorem6SubdiskOrderDip
import Db666Verify.TheoremQuad4Hub
import Db666Verify.Orbit8GlobalClosure
import Db666Verify.ContinuousTopologyBridge
import Db666Verify.Theorem7PairDual6
import Db666Verify.FilkovicTKBridge
import Db666Verify.GlobalDb666CubeCover
import Db666Verify.Db666GlobalRefutation
import Db666Verify.LratVerifyFast
import Db666Verify.NonVacuityWitness
import Db666Verify.Theta2610Graph
import Db666Verify.Theta2610CubeCover293
import Db666Verify.Factor6Discharging
import Db666Verify.CellularCoreDischarging
import Db666Verify.LeafPruning2Core
import Db666Verify.SparsityHBridge
import Db666Verify.CyclicRunBounds
import Db666Verify.Theta288Graph
import Db666Verify.Theta288CubeCover34
import Db666Verify.Theta288GlobalRefutation
import Db666Verify.AllTwistedBooleanLemmas
import Db666Verify.ThetaAllTwistedSanity
import Db666Verify.ThetaLpsParity
import Db666Verify.ThetaFaceColorParity
import Db666Verify.Genus0FaceColoring
import Db666Verify.Theta2610GlobalRefutation
import Db666Verify.EdgeChainRealization
import Db666Verify.EmbeddedGap88
import Db666Verify.Theta2610KD

-- Axiom audit (Totality & Transparency check):
#print axioms Db666.cwBefore_reversal
#print axioms Db666.shared1_cpp_eq_geometric
#print axioms Db666.shared2_cpp_eq_geometric
#print axioms Db666.closerRail_cpp_eq_geometric
#print axioms Db666.barrier1_and_6_separated_cannot_meet
#print axioms Db666.barrier2_parallel_rail_implication
#print axioms Db666.barrier3_vertex_chord_exact_odd_parity
#print axioms Db666.barrier4_and_7_disjoint_pockets
#print axioms Db666.barrier5_self_cage
#print axioms Db666.barrier8_same_curve_double_chord_cage
#print axioms Db666.euler_universal_iff
#print axioms Db666.euler_double_hairpin_count
#print axioms Db666.cpp_forb16_exact_match
#print axioms Db666.euler_antiparallel_impossible
#print axioms Db666.euler_hairpin_nonhairpin_2_of_6
#print axioms Db666.all_12_seeds_verified
#print axioms Db666.triangle_law_iff
#print axioms Db666.barrier6_c2_triple_separation
#print axioms Db666.c2_triple_dead10_weights
#print axioms Db666.c2_triple_cyclic_orders_count
#print axioms Db666.c2_triple_dead10_nonplanar
#print axioms Db666.c2_triple_pc8_planar_witness
#print axioms Db666.lawA_nested_disjoint_vertex_arm
#print axioms Db666.lawB_one_cross_region_exit
#print axioms Db666.lawA_and_lawB_concrete_witnesses_nonplanar
#print axioms Db666.v5_single_arm_jordan_parity
#print axioms Db666.v5_per_strand_forbid
#print axioms Db666.v5_shared_hub_parity_necessary
#print axioms Db666.v5_extra6_nonplanar
#print axioms Db666.cpp_v3v2_forbid_exact_match
#print axioms Db666.v5_all_102_surviving_planar
#print axioms Db666.ProofTree.sound
#print axioms Db666.branch_closed_of_fin_cover
#print axioms Db666.two_stage_partition_closed
#print axioms Db666.cegar_refutation_sound
#print axioms Db666.cutcache_drop_false_lit_sound
#print axioms Db666.p1_5_vb0_p2_2_p3_0_ledger_verified
#print axioms Db666.p1_5_vb0_p2_2_p3_0_closed
#print axioms Db666.db666_degree_sequence
#print axioms Db666.db666_simple_and_bipartite
#print axioms Db666.db666_thrackle_crossing_counts
#print axioms Db666.cpp_ep_and_vpairs_exact_match
#print axioms Db666.c2_triples_independent
#print axioms Db666.runRupHints_sound
#print axioms Db666.checkRupStep_sound
#print axioms Db666.checkRupProof_sound
#print axioms Db666.rup_cegar_no_thrackle
#print axioms Db666.php32_unsat_verified
#print axioms Db666.checkLratRup_sound
#print axioms Db666.checkLratRat_equisat
#print axioms Db666.checkLratProof_sound
#print axioms Db666.cadical_php32_lrat_verified
#print axioms Db666.lrat_rat_delete_verified
#print axioms Db666.tseitin_and_iff
#print axioms Db666.tseitin_xor2_iff
#print axioms Db666.tseitin_xnor_iff
#print axioms Db666.sinz_amo_sound
#print axioms Db666.exact1_sinz_sound
#print axioms Db666.sinzAmoTail_complete
#print axioms Db666.xor_chain_sound
#print axioms Db666.alphaFin_involutive
#print axioms Db666.alphaFin_no_fixed
#print axioms Db666.alphaFin_bijective
#print axioms Db666.facePerm_bijective
#print axioms Db666.euler_surgery_invariant
#print axioms Db666.initDisk5_and_6_valid_genus0
#print axioms Db666.combDisk5_surgery_preserves_genus0
#print axioms Db666.combDisk6_surgery_preserves_genus0
#print axioms Db666.dbEval_append
#print axioms Db666.db666_leaf_lrat_refutation
#print axioms Db666.ProofTree.ofLrat
#print axioms Db666.db666_two_stage_lrat_closure
#print axioms Db666.seedCertOf_verified
#print axioms Db666.db666_global_nonexistence_schema
#print axioms Db666.dbEval_clauseListToDB_eq_cnfEval
#print axioms Db666.dbEval_clauseListToDB
#print axioms Db666.forbidPatternClause_sound
#print axioms Db666.Db666SatEncoding.fullDB_sound
#print axioms Db666.db666_encoded_lrat_refutation
#print axioms Db666.db666_encoded_lrat_refutation_with_cuts
#print axioms Db666.ProofTree.ofEncodedLrat
#print axioms Db666.dbEval_exact1_sinz_sound
#print axioms Db666.dbEval_xor_chain_sound
#print axioms Db666.v5_forbid_db_sound
#print axioms Db666.blockingClause_eval_eq_not_cube
#print axioms Db666.blockingClause_iff_not_cube
#print axioms Db666.cegar_oracle_cut_sound
#print axioms Db666.blockingClause_subsumes
#print axioms Db666.cegar_cut_minimization_sound
#print axioms Db666.global_cut_cache_orbit_invariant
#print axioms Db666.dbEval_base_append_cache
#print axioms Db666.dbEval_base_append_orbit_cache
#print axioms Db666.cegar_orbit_cache_lrat_refutation
#print axioms Db666.ProofTree.ofCegarCacheLrat
#print axioms Db666.db666_real_leaf_lrat_verified
#print axioms Db666.db666_real_leaf_core_unsat
#print axioms Db666.dbEval_subset_unsat
#print axioms Db666.dbEval_rename_subset_unsat
#print axioms Db666.enumWalks_complete
#print axioms Db666.enumWalks_sound
#print axioms Db666.filtered_enum_complete
#print axioms Db666.thrackleStep_enum_complete
#print axioms Db666.thrackleStep_crossed_nodup
#print axioms Db666.list_cover_closed
#print axioms Db666.ProofTree.ofWalkEnum
#print axioms Db666.ProofTree.ofFilteredWalkEnum
#print axioms Db666.db666_c1_crossing_depths
#print axioms Db666.orbit_representative_refutation
#print axioms Db666.orbit_representative_proofTree
#print axioms Db666.d6All_length
#print axioms Db666.d6Act_mul
#print axioms Db666.d6Act_bijective
#print axioms Db666.d6_preserves_c6_adj
#print axioms Db666.orbit8_zface_reduction
#print axioms Db666.db666_symmetry_reduced_global_schema
#print axioms Db666.db666_stage2_cegar_cuts_nonempty
#print axioms Db666.db666_stage2_cegar_lrat_verified
#print axioms Db666.db666_stage2_cegar_core_unsat
#print axioms Db666.db666_stage2_cegar_leaf_refuted
#print axioms Db666.db666_stage2_cegar_full_unsat
#print axioms Db666.combMap_chi_eq_two_iff
#print axioms Db666.euler_genus_zero_iff
#print axioms Db666.euler_pos_genus_nonplanar
#print axioms Db666.euler_nonpos_not_genus0
#print axioms Db666.disk_oracle_rejection_implies_nonplanar
#print axioms Db666.disk_oracle_blocking_clause_sound
#print axioms Db666.disk_oracle_minimization_sound
#print axioms Db666.disk_oracle_cegar_lrat_refutation
#print axioms Db666.k33SigmaFin_bijective
#print axioms Db666.k33TorusMap_comb_axioms
#print axioms Db666.k33TorusMap_valid_and_torus
#print axioms Db666.k33TorusMap_genus_one
#print axioms Db666.k33TorusMap_oracle_rejected
#print axioms Db666.verifyLratFiles_sound
#print axioms Db666.p1_5_vb0_p2_2_p3_9_ledger_verified
#print axioms Db666.p1_5_vb0_p2_2_p3_9_closed
#print axioms Db666.p1_5_vb0_p2_2_p3_11_ledger_verified
#print axioms Db666.p1_5_vb0_p2_2_p3_11_closed
#print axioms Db666.p1_5_vb0_p2_2_stage1_map_verified
#print axioms Db666.p1_5_vb0_p2_2_p3_28_ledger_verified
#print axioms Db666.p1_5_vb0_p2_2_p3_28_closed
#print axioms Db666.p1_5_vb0_p2_2_p3_21_ledger_verified
#print axioms Db666.p1_5_vb0_p2_2_p3_21_closed
#print axioms Db666.p1_5_vb0_p2_2_p3_26_ledger_verified
#print axioms Db666.p1_5_vb0_p2_2_p3_26_closed
#print axioms Db666.p1_5_vb0_p2_2_p3_27_ledger_verified
#print axioms Db666.p1_5_vb0_p2_2_p3_27_closed
#print axioms Db666.p1_5_vb0_p2_2_p3_16_ledger_verified
#print axioms Db666.p1_5_vb0_p2_2_p3_16_closed
#print axioms Db666.p1_5_vb0_p2_2_p3_17_ledger_verified
#print axioms Db666.p1_5_vb0_p2_2_p3_17_closed
#print axioms Db666.p1_5_vb0_p2_2_p3_22_ledger_verified
#print axioms Db666.p1_5_vb0_p2_2_p3_22_closed
#print axioms Db666.p1_5_vb0_p2_2_p3_14_ledger_verified
#print axioms Db666.p1_5_vb0_p2_2_p3_14_closed
#print axioms Db666.p1_5_vb0_p2_2_p3_6_ledger_verified
#print axioms Db666.p1_5_vb0_p2_2_p3_6_closed
#print axioms Db666.cnfUnsat_iff_not_cnfSat
#print axioms Db666.cnf_eval_mono
#print axioms Db666.cnf_unsat_mono
#print axioms Db666.cnf_append_left_unsat
#print axioms Db666.cnf_append_right_unsat
#print axioms Db666.cnf_unsat_via_projection
#print axioms Db666.cnf_subset_lrat_unsat
#print axioms Db666.subgraph_projection_unsat
#print axioms Db666.drop_p3_unsat_implies_full_unsat
#print axioms Db666.drop_p3_p4_unsat_implies_full_unsat
#print axioms Db666.drop_p3_p4_cnf_lrat_closes_all_walks
#print axioms Db666.law_quad_disjoint_empty
#print axioms Db666.law_quad_exclusion
#print axioms Db666.law_3sec_deg2_separation
#print axioms Db666.law_quad_3sec_blocking_clause_sound
#print axioms Db666.law_sep_zero_cross
#print axioms Db666.law_pocket_one_cross_barrier
#print axioms Db666.law_sep_pocket_blocking_clause_sound
#print axioms Db666.odd_parity_le_two_eq_one
#print axioms Db666.sibling_arms_odd_parity_exact_one
#print axioms Db666.law_sibcut_halfdisk_exact_one
#print axioms Db666.law_sibcut_blocking_clause_sound
#print axioms Db666.outer_disk_forced_crossing
#print axioms Db666.subdisk_euler_two_crossing_obstruction
#print axioms Db666.law_subdisk_outer_cross_and_euler_bound
-- ThrackleDefinition.lean
#print axioms Db666.ThracklePlanarization.transverse_forbids_tangent
#print axioms Db666.ThracklePlanarization.transverse_forbids_triple_crossing
#print axioms Db666.ThracklePlanarization.thrackle_crossing_count
#print axioms Db666.ThracklePlanarization.thrackle_planar_vertex_count_eq
#print axioms Db666.ThracklePlanarization.thrackle_planar_edge_count_eq
#print axioms Db666.ThracklePlanarization.thrackle_euler_forced_faces
#print axioms Db666.db666_thrackle_planarization_params
#print axioms Db666.c6_thrackle_planarization_params
-- PlanarMapTheory.lean
#print axioms Db666.RotationSystem.handshaking_and_face_dart_sum
#print axioms Db666.eulerPoincare_genus_zero_iff
#print axioms Db666.planar_edge_deletion_monotonicity
#print axioms Db666.nonplanar_submap_obstruction
#print axioms Db666.euler_planar_edge_bound_simple
#print axioms Db666.euler_planar_edge_bound_triangle_free
#print axioms Db666.k5_no_planar_rotation_system
#print axioms Db666.k33_no_planar_rotation_system
#print axioms Db666.k33TorusRotationSystem_complete
-- FaceDiskDecomposition.lean
#print axioms Db666.c6_planarization_euler_counts
#print axioms Db666.canonicalC6Seed_verified
#print axioms Db666.face_chord_crossCount_iff_chordsCross
#print axioms Db666.global_edge_walk_sound_and_complete
#print axioms Db666.global_thrackle_refuted_by_walk_enum
#print axioms Db666.no_global_thrackle_of_any_face_violation
#print axioms Db666.face_cut_violation_blocking_clause_sound
-- ThrackleGlobalBridge.lean
#print axioms Db666.planar_thrackle_encoded_lrat_refutation
#print axioms Db666.planar_thrackle_disk_oracle_cegar_refutation
#print axioms Db666.planar_thrackle_drop_p3_p4_closes_all_walks
#print axioms Db666.no_planar_combinatorial_thrackle_db666
#print axioms Db666.no_continuous_s2_thrackle_db666
-- ThrackleConwayBounds.lean
#print axioms Db666.db666_violates_conway_bound
#print axioms Db666.conway_bound_implies_db666_not_thrackleable
#print axioms Db666.db666_is_bipartite_and_even_cycles
#print axioms Db666.c4_all_four_alternating_maps_toroidal
#print axioms Db666.c4_not_thrackleable
#print axioms Db666.c6_thrackle_map_verified
#print axioms Db666.c6_is_thrackleable
-- Theorem5SubdiskStrip.lean
#print axioms Db666.SubdiskStripPair.disjoint_symm
#print axioms Db666.SubdiskStripPair.empty_fourth_quadrant
#print axioms Db666.subdisk_strip_from_L
#print axioms Db666.subdisk_strip_from_M
#print axioms Db666.subdisk_strip_from_R
#print axioms Db666.L_SubdiskStrip
#print axioms Db666.opp_subdisk_vertex_chord_parity
#print axioms Db666.opp_subdisk_vertex_chord_counts
#print axioms Db666.opp_subdisk_four_object_separation
#print axioms Db666.L_OppSubdisk
#print axioms Db666.v5_shared_arm_pins_sector
#print axioms Db666.v5_adjacent_hub_sector_pin
#print axioms Db666.v5_adjacent_hub_sector_pin_finite
#print axioms Db666.theorem5_blocking_clause_sound
#print axioms Db666.theorem5a_strip_blocking_clause_sound
#print axioms Db666.theorem5b_opp_subdisk_blocking_clause_sound
#print axioms Db666.v5_adjacent_hub_sector_pin_sound
-- Theorem6SubdiskOrderDip.lean
#print axioms Db666.outer_orderInverted_eq_chordsCross
#print axioms Db666.outer_same_segment_cross_iff_order_reversed
#print axioms Db666.diskModel_outer_same_segment_cross_iff
#print axioms Db666.thrackle_inner_crossing_eq_one_sub_outer
#print axioms Db666.law_subdisk_full_admissible_iff_euler
#print axioms Db666.law_subdisk_full_realizability_requires_admissible_order
#print axioms Db666.law_subdisk_full_obstruction
#print axioms Db666.subdisk_full_zero_outer_inversion_unsat
#print axioms Db666.dip_chord_parity_returns_to_start_side
#print axioms Db666.dip_chord_three_subarc_budget
#print axioms Db666.dip_chord_exact_one_split
#print axioms Db666.dip_chord_zero_total_forces_all_zero
#print axioms Db666.law_dip_chord_same_side_outer_dip_blocks_inner
#print axioms Db666.law_dip_chord_same_side_inner_double_crossing_impossible
#print axioms Db666.law_dip_chord_same_side_zero_crossing_obstruction
#print axioms Db666.law_dip_chord_opposite_sides_inner_arm_only_crosses_dip
#print axioms Db666.law_dip_chord_opposite_sides_outer_blocks_dip
#print axioms Db666.law_dip_chord_opposite_sides_fixes_bfirst
#print axioms Db666.law_dip_chord_opposite_sides_both_branches_obstruction
#print axioms Db666.theorem6_obstruction_false
#print axioms Db666.theorem6_subdisk_order_dip_blocking_clause_sound
#print axioms Db666.theorem6_subdisk_full_oracle_blocking_clause_sound
-- TheoremQuad4Hub.lean
#print axioms Db666.cyclic_order_disjoint_chords_noncrossing
#print axioms Db666.disjoint_pocket_barrier_in_disk
#print axioms Db666.bridge_dual_symm
#print axioms Db666.enumBridgeWalks_complete
#print axioms Db666.bridge5FaceHasCompatiblePair_complete
#print axioms Db666.law_bridge5face_sound
#print axioms Db666.bridge5face_opposite_corners_unsat
#print axioms Db666.bridge5face_disjoint_masks_unsat
#print axioms Db666.law_halfdisk_case_2_1a
#print axioms Db666.law_halfdisk_case_2_1b
#print axioms Db666.law_halfdisk_case_2_2_vertex
#print axioms Db666.law_halfdisk_case_2_2_curve
#print axioms Db666.law_halfdisk_disjoint_trap_sound
#print axioms Db666.law_quad4hub_sound
#print axioms Db666.law_quad4hub_blocking_clause_sound
-- Orbit8GlobalClosure.lean
#print axioms Db666.orbit8_p3_partition_lengths
#print axioms Db666.orbit8_p3_partition_nodup
#print axioms Db666.orbit8_p3_partition_disjoint
#print axioms Db666.orbit8_p3_partition_exhaustive
#print axioms Db666.orbit8_p3_partition_exact
#print axioms Db666.orbit8_p4_totals_verified
#print axioms Db666.orbit8_closed12_ledgers_verified
#print axioms Db666.orbit8_closed12_refutes
#print axioms Db666.orbit8_twelve_branches_closed
#print axioms Db666.orbit8_proofTree_from_remaining17
#print axioms Db666.orbit8_complete_closure_from_remaining17
#print axioms Db666.orbit8_no_continuous_s2_thrackle_from_remaining17
-- ContinuousTopologyBridge.lean
#print axioms Db666.S2JordanSchoenfliesModel.opposite_disks_crossOdd
#print axioms Db666.TopologicalS2Thrackle.topological_s2_thrackle_induces_planarization
#print axioms Db666.TopologicalS2Thrackle.topological_s2_thrackle_induces_genus0_map
#print axioms Db666.topological_s2_thrackle_satisfies_continuous_interface
#print axioms Db666.no_topological_s2_thrackle_db666
#print axioms Db666.c4_canonical_rotation_not_genus0
#print axioms Db666.no_topological_s2_thrackle_c4
-- Orbit8Partition.lean (p3 = 10) & Orbit8GlobalClosure.lean (13/16)
#print axioms Db666.p1_5_vb0_p2_2_p3_10_ledger_verified
#print axioms Db666.p1_5_vb0_p2_2_p3_10_closed
#print axioms Db666.orbit8_p3_partition13_exact
#print axioms Db666.orbit8_p4_totals13_verified
#print axioms Db666.orbit8_closed13_ledgers_verified
#print axioms Db666.orbit8_closed13_refutes
#print axioms Db666.orbit8_thirteen_branches_closed
#print axioms Db666.orbit8_proofTree_from_remaining16
#print axioms Db666.orbit8_complete_closure_from_remaining16
#print axioms Db666.orbit8_no_continuous_s2_thrackle_from_remaining16
-- Theorem7PairDual6.lean
#print axioms Db666.dipPin_cyclic_separation
#print axioms Db666.L_DipPin
#print axioms Db666.L_DipPin_two_siblings_conflict
#print axioms Db666.dual_3cr_symm
#print axioms Db666.dual_3cr_structure_verified
#print axioms Db666.enumDual6Walks_complete
#print axioms Db666.enumDual6Walks_sound
#print axioms Db666.dual6HasCompatiblePair_complete
#print axioms Db666.faceChord_strict_inversion_crosses
#print axioms Db666.faceChord_disjoint_rank_ge_of_lt
#print axioms Db666.faceChord_disjoint_rank_le_of_gt
#print axioms Db666.faceChord5_unique_first_exit_forces_rank_ge
#print axioms Db666.faceChord5_unique_first_exit_forces_rank_le
#print axioms Db666.faceChord6_unique_first_exit_forces_rank_ge
#print axioms Db666.faceChord6_unique_first_exit_forces_rank_le
#print axioms Db666.bridge5FaceChordMinHasCompatiblePair_complete
#print axioms Db666.bridge5FaceChordMaxHasCompatiblePair_complete
#print axioms Db666.dual6FaceChordMinHasCompatiblePair_complete
#print axioms Db666.dual6FaceChordMaxHasCompatiblePair_complete
#print axioms Db666.law_pair_dual6_face_chord_sound
#print axioms Db666.theorem7_blocking_clause_sound
#print axioms Db666.theorem7_sat_encoding_lrat_refutation
#print axioms Db666.dual6_motif1_face_chord_prunes_triangle5_unsat
#print axioms Db666.dual6_motif1_face_chord_max_empty_unsat
#print axioms Db666.dual6_opposite_corners_unsat
#print axioms Db666.bridge5_face_chord_empty_witnesses_unsat
-- Orbit8Partition.lean (p3 = 7, p3 = 18) & Orbit8GlobalClosure.lean (15/14)
#print axioms Db666.p1_5_vb0_p2_2_p3_7_ledger_verified
#print axioms Db666.p1_5_vb0_p2_2_p3_7_closed
#print axioms Db666.p1_5_vb0_p2_2_p3_18_ledger_verified
#print axioms Db666.p1_5_vb0_p2_2_p3_18_closed
#print axioms Db666.orbit8_p3_partition15_exact
#print axioms Db666.orbit8_p4_totals15_verified
#print axioms Db666.orbit8_closed15_ledgers_verified
#print axioms Db666.orbit8_closed15_refutes
#print axioms Db666.orbit8_fifteen_branches_closed
#print axioms Db666.orbit8_proofTree_from_remaining14
#print axioms Db666.orbit8_complete_closure_from_remaining14
#print axioms Db666.orbit8_no_continuous_s2_thrackle_from_remaining14
-- FilkovicTKBridge.lean
#print axioms Db666.CrossingPattern.crossOrder_swap
#print axioms Db666.TopologicalS2Thrackle.toCrossingPattern
#print axioms Db666.topological_s2_thrackle_satisfies_T
#print axioms Db666.topological_s2_thrackle_T_order_equation
#print axioms Db666.slitBoundaryPos_plus_mono
#print axioms Db666.slitBoundaryPos_minus_antimono
#print axioms Db666.slitBoundaryPos_inj
#print axioms Db666.slitDisk_crossOdd_eq_chordsCross
#print axioms Db666.slitDisk_adj_or_same_zero_cross
#print axioms Db666.slitDisk_disjoint_at_most_one_cross
#print axioms Db666.topological_s2_thrackle_satisfies_K1_K2
#print axioms Db666.filkovic_TK_lrat_refutes_topological_s2_thrackle
#print axioms Db666.filkovic_TK_lrat_refutes_factored
-- Orbit8Partition.lean (p3 = 1, p3 = 4) & Orbit8GlobalClosure.lean (17/12)
#print axioms Db666.p1_5_vb0_p2_2_p3_1_ledger_verified
#print axioms Db666.p1_5_vb0_p2_2_p3_1_closed
#print axioms Db666.p1_5_vb0_p2_2_p3_4_ledger_verified
#print axioms Db666.p1_5_vb0_p2_2_p3_4_closed
#print axioms Db666.orbit8_p3_partition17_exact
#print axioms Db666.orbit8_p4_totals17_verified
#print axioms Db666.orbit8_closed17_ledgers_verified
#print axioms Db666.orbit8_closed17_refutes
#print axioms Db666.orbit8_seventeen_branches_closed
#print axioms Db666.orbit8_proofTree_from_remaining12
#print axioms Db666.orbit8_complete_closure_from_remaining12
#print axioms Db666.orbit8_no_continuous_s2_thrackle_from_remaining12
-- Orbit8Partition.lean (p3 = 5, p3 = 8) & Orbit8GlobalClosure.lean (19/10)
#print axioms Db666.p1_5_vb0_p2_2_p3_5_ledger_verified
#print axioms Db666.p1_5_vb0_p2_2_p3_5_closed
#print axioms Db666.p1_5_vb0_p2_2_p3_8_ledger_verified
#print axioms Db666.p1_5_vb0_p2_2_p3_8_closed
#print axioms Db666.orbit8_p3_partition19_exact
#print axioms Db666.orbit8_p4_totals19_verified
#print axioms Db666.orbit8_closed19_ledgers_verified
#print axioms Db666.orbit8_closed19_refutes
#print axioms Db666.orbit8_nineteen_branches_closed
#print axioms Db666.orbit8_proofTree_from_remaining10
#print axioms Db666.orbit8_complete_closure_from_remaining10
#print axioms Db666.orbit8_no_continuous_s2_thrackle_from_remaining10
-- Orbit8Partition.lean (p3 = 15, p3 = 25) & Orbit8GlobalClosure.lean (21/8)
#print axioms Db666.p1_5_vb0_p2_2_p3_15_ledger_verified
#print axioms Db666.p1_5_vb0_p2_2_p3_15_closed
#print axioms Db666.p1_5_vb0_p2_2_p3_25_ledger_verified
#print axioms Db666.p1_5_vb0_p2_2_p3_25_closed
#print axioms Db666.orbit8_p3_partition21_exact
#print axioms Db666.orbit8_p4_totals21_verified
#print axioms Db666.orbit8_closed21_ledgers_verified
#print axioms Db666.orbit8_closed21_refutes
#print axioms Db666.orbit8_twentyone_branches_closed
#print axioms Db666.orbit8_proofTree_from_remaining8
#print axioms Db666.orbit8_complete_closure_from_remaining8
#print axioms Db666.orbit8_no_continuous_s2_thrackle_from_remaining8
-- GlobalDb666CubeCover.lean
#print axioms Db666.db666_33_cubes_count
#print axioms Db666.dbEval_cubeUnitClausesFrom
#print axioms Db666.dbEval_cubeUnitClauses
#print axioms Db666.restrictCube_sound
#print axioms Db666.exists_empty_cube_sat
#print axioms Db666.checkTautCover_sound
#print axioms Db666.db666_33_cubes_tautology_cover
#print axioms Db666.cubesDisjoint_sound
#print axioms Db666.pairwiseDisjointCubes_sound
#print axioms Db666.db666_33_cubes_pairwise_disjoint
#print axioms Db666.db666_33_cubes_global_unsat_from_lrat
-- Db666GlobalRefutation.lean
#print axioms Db666.slit2BoundaryPos_e1Plus_mono
#print axioms Db666.slit2BoundaryPos_e1Minus_antimono
#print axioms Db666.slit2BoundaryPos_e2Plus_mono
#print axioms Db666.slit2BoundaryPos_e2Minus_antimono
#print axioms Db666.slit2BoundaryPos_inj
#print axioms Db666.slit2Disk_crossOdd_eq_chordsInterleave2
#print axioms Db666.slit2Disk_adj_or_same_zero_cross
#print axioms Db666.slit2Disk_disjoint_at_most_one_cross
#print axioms Db666.topological_s2_thrackle_satisfies_D2_chord_only
#print axioms Db666.sgnLexLtAux_irrefl
#print axioms Db666.sgnLexLtAux_asym
#print axioms Db666.sgnLexLtAux_trans
#print axioms Db666.sgnLexLtAux_total_or_eq
#print axioms Db666.sgnLexLe_refl
#print axioms Db666.sgnLexLe_total
#print axioms Db666.sgnLexLe_trans
#print axioms Db666.isLexMinSgn_of_sgnOf_eq
#print axioms Db666.exists_min_fin
#print axioms Db666.exists_lexMin_in_orbit
#print axioms Db666.exists_r3_sink_same_sgn
#print axioms Db666.exists_lexMin_r3_sink
#print axioms Db666.db666_global_nonexistence_from_33_lrat
#print axioms Db666.db666_topological_s2_thrackle_nonexistence_from_33_lrat

-- LratVerifyFast.lean & LratCliFast.lean
#print axioms Db666.fastDbLookup_eq_some_iff
#print axioms Db666.fastDbEval_of_lookup
#print axioms Db666.fastDbEval_deleteOne
#print axioms Db666.fastDbEval_delete
#print axioms Db666.pushNones_size
#print axioms Db666.pushNones_getElem?_some
#print axioms Db666.fastDbEval_set
#print axioms Db666.fastDbSet_getElem?_self
#print axioms Db666.getMark_eq_of_getElem?
#print axioms Db666.pushZeros_size
#print axioms Db666.getMark_pushZeros
#print axioms Db666.getMark_setMark_self
#print axioms Db666.getMark_setMark_ne
#print axioms Db666.marksSub_refl
#print axioms Db666.marksSub_trans
#print axioms Db666.marksSound_of_marksSub
#print axioms Db666.marksSound_of_all_zero
#print axioms Db666.marksSound_isFalsified
#print axioms Db666.marksSound_setMark_litTrue
#print axioms Db666.trailExtends_refl
#print axioms Db666.trailExtends_trans
#print axioms Db666.trailPrefix_refl
#print axioms Db666.trailPrefix_trans
#print axioms Db666.trailPrefix_push
#print axioms Db666.clearSlot_sub
#print axioms Db666.clearSlot_hit
#print axioms Db666.unwindAux_getMark
#print axioms Db666.unwind_marksSub
#print axioms Db666.clearTrail_all_zero
#print axioms Db666.scanClauseAux_some_ne_some_none
#print axioms Db666.scanClauseAux_sound
#print axioms Db666.assignLit_trail
#print axioms Db666.assignLit_sound
#print axioms Db666.assumeNegClause_trail
#print axioms Db666.assumeNegClause_sound
#print axioms Db666.runLratHintsFast_trail
#print axioms Db666.runLratHintsFast_sound
#print axioms Db666.checkLratRupFast_clean
#print axioms Db666.checkLratRupFast_sound
#print axioms Db666.checkOneRatClause_marksSub
#print axioms Db666.checkOneRatClause_sound
#print axioms Db666.checkAllRatClauses_sound
#print axioms Db666.checkLratRatFast_clean
#print axioms Db666.checkLratRatFast_equisat
#print axioms Db666.initFastState_clean
#print axioms Db666.stepFast_sound
#print axioms Db666.runLratFast_sound
#print axioms Db666.checkLratFast_sound
#print axioms Db666.cadical_php32_lrat_fast_verified
#print axioms Db666.lrat_rat_delete_fast_verified
#print axioms Db666.verifyLratBytesFast_sound

-- Non-vacuity witness & Theta(2,6,10) formalization axiom audit:
#print axioms Db666.topologicalS2Thrackle_nonvacuous
#print axioms Db666.slitDiskData_nonvacuous
#print axioms Db666.slit2DiskData_nonvacuous
#print axioms Db666.theta2610_is_bipartite
#print axioms Db666.theta2610_degree_sequence
#print axioms Db666.theta2610_combinatorial_invariants
#print axioms Db666.theta2610_planarization_counts
#print axioms Db666.theta2610_293_cubes_count
#print axioms Db666.theta2610_indexed_leaves_map_snd
#print axioms Db666.theta2610_293_cubes_tautology_cover
#print axioms Db666.theta2610_293_cubes_pairwise_disjoint
#print axioms Db666.theta2610_293_cubes_global_unsat_from_lrat
#print axioms Db666.theta2610_293_cubes_global_unsat_fast
#print axioms Db666.theta2610_no_topological_s2_thrackle
#print axioms Db666.theta2610_no_topological_s2_thrackle_fast
#print axioms Db666.theta2610_implies_conditional_57_46_bounds

-- Factor-6 discharging formalization axiom audit:
#print axioms Db666.factor6_lemma4_d12
#print axioms Db666.factor6_lemma4_d14
#print axioms Db666.factor6_lemma4_d16
#print axioms Db666.factor6_lemma4_dge18
#print axioms Db666.factor6_lemma4
#print axioms Db666.sumQ2_le_sumU12
#print axioms Db666.factor6_counting_theorem
#print axioms Db666.factor6_core_bound_general
#print axioms Db666.factor6_core_bound_bipartite
#print axioms Db666.factor6_leaf_restore
#print axioms Db666.factor6_lemma5_components
#print axioms Db666.factor6_lemma5_general
#print axioms Db666.factor6_lemma5_bipartite
#print axioms Db666.tightD12Face_admissible
#print axioms Db666.tightD12Face_sharp
#print axioms Db666.tightD14Face_admissible
#print axioms Db666.tightD14Face_sharp
#print axioms Db666.tightD18Face_admissible
#print axioms Db666.tightD18Face_sharp
#print axioms Db666.theta2610_and_theta288_imply_57_46_bounds

-- v3.3 Combinatorial Cellular-Core Discharging axiom audit:
#print axioms Db666.four_distinct_not_in_triple
#print axioms Db666.shared_edges_le_one_of_le_three_verts_no_p2
#print axioms Db666.CellularCore.cellularCore_handshaking
#print axioms Db666.CellularCore.sum_long_faceQ2_eq_two_n2
#print axioms Db666.CellularCore.sum_long_u12_eq_charge_cons
#print axioms Db666.CellularCore.toLongFaceData_admissible
#print axioms Db666.CellularCore.buildLongFaces_admissible
#print axioms Db666.CellularCore.sumQ2_buildLongFaces
#print axioms Db666.CellularCore.sumU12_buildLongFaces
#print axioms Db666.CellularCore.cellularCore_bound_general
#print axioms Db666.CellularCore.cellularCore_bound_bipartite
#print axioms Db666.cellularCore_nonvacuous
#print axioms Db666.cycle12_satisfies_57_46_bipartite
#print axioms Db666.cellularCore_implies_coreDecomp
#print axioms Db666.theta2610_and_theta288_imply_57_46_bounds_from_cores

-- v3.4 External-Hypothesis Closure modules axiom audit:
-- LeafPruning2Core.lean
#print axioms Db666.FinGraph.deleteVertex_iso_counts
#print axioms Db666.FinGraph.deleteVertex_leaf_counts
#print axioms Db666.FinGraph.deleteVertex_leaf_unique_edge
#print axioms Db666.exists_twoCore_decomposition
#print axioms Db666.forest_edges_le_verts
#print axioms Db666.factor6_restore_leaves_and_isolated
#print axioms Db666.factor6_graph_bound_of_twoCore
#print axioms Db666.witnessC6LeafIso_twoCore_exact
#print axioms Db666.witnessC6LeafIso_decomposition
#print axioms Db666.witnessForestP3Iso_empty_core
-- SparsityHBridge.lean
#print axioms Db666.shared_edges_lt_shared_verts_of_proper_subpath
#print axioms Db666.two_cycles_shared_verts_le
#print axioms Db666.hex_disjoint_of_le_ten
#print axioms Db666.hex_at_most_one_vert_with_d12
#print axioms Db666.hex_no_shared_edge_of_le_12
#print axioms Db666.oct_disjoint_of_oct
#print axioms Db666.oct_at_most_one_vert_with_d10
#print axioms Db666.oct_no_shared_edge_of_le_10
#print axioms Db666.oct_at_most_three_verts_with_d12
#print axioms Db666.oct_d12_shared_edges_le_one_from_sparsityH
#print axioms Db666.deg2_between_short_faces_forces_theta288
#print axioms Db666.no_deg2_between_short_faces_of_no_theta288
#print axioms Db666.deg2_incident_to_long_face_of_no_theta288
-- CyclicRunBounds.lean
#print axioms Db666.cyclicContacts_satisfy_dumbbellGaps
#print axioms Db666.d12_oct_endpoints_from_contacts
#print axioms Db666.d14_local_from_contacts
#print axioms Db666.d16_local_from_contacts
#print axioms Db666.dge18_local_from_contacts
#print axioms Db666.longFaceAdmissible_from_contacts
#print axioms Db666.cyclic_walk_nonadj_endpoints
#print axioms Db666.d12_cyclic_walk_endpoints
-- Theta288Graph.lean
#print axioms Db666.theta288_is_bipartite
#print axioms Db666.theta288_degree_sequence
#print axioms Db666.theta288_combinatorial_invariants
#print axioms Db666.theta288_planarization_counts
-- Theta288CubeCover34.lean & Theta288GlobalRefutation.lean
#print axioms Db666.theta288_34_cubes_count
#print axioms Db666.theta288_34_cubes_tautology_cover
#print axioms Db666.theta288_34_cubes_pairwise_disjoint
#print axioms Db666.theta288_34_cubes_global_unsat_fast
#print axioms Db666.theta288_no_topological_s2_thrackle_fast
#print axioms Db666.theta288_no_topological_s2_thrackle
-- AllTwistedBooleanLemmas.lean, ThetaAllTwistedSanity.lean & ThetaLpsParity.lean
#print axioms AllTwistedBoolean.switching_conjugates_steps
#print axioms AllTwistedBoolean.switching_conjugates_walks
#print axioms AllTwistedBoolean.bipartite_clears_edge_twists
#print axioms Db666.thetaPoleRotation_chi
#print axioms Db666.thetaFaceCycles_valid
#print axioms Db666.theta288PoleRotation_chi
#print axioms Db666.theta288FaceCycles_valid
#print axioms Db666.extractTheta2610_matches_poleRotation
#print axioms Db666.extractTheta288_matches_poleRotation
#print axioms Db666.theta2610_path_pair_crossings
#print axioms Db666.theta288_path_pair_crossings
#print axioms Db666.lps_theta_parity_forbids_rot0
#print axioms Db666.theta2610_rot0_impossible_of_s2_parity
#print axioms Db666.theta288_rot0_impossible_of_s2_parity

-- Piece B (ThetaFaceColorParity) & Piece A (Genus0FaceColoring) axiom audit:
#print axioms Db666.FaceColoring.sigma_jump
#print axioms Db666.FaceColoring.crossDart_jump_02
#print axioms Db666.FaceColoring.crossDart_jump_13
#print axioms Db666.FaceColoring.edge_endpoint_xor
#print axioms Db666.FaceColoring.theta2610_faceColoring_forbids_rot0
#print axioms Db666.FaceColoring.theta288_faceColoring_forbids_rot0
#print axioms Db666.cardVec_ker_mul_im
#print axioms Db666.boundaryP_coboundaryD
#print axioms Db666.cardVec_ker_coboundaryD
#print axioms Db666.evenParity_le_cardVec_im_boundaryP
#print axioms Db666.exists_faceColoring_of_genus0_map
#print axioms Db666.exists_faceColoring_of_connected_thrackle
#print axioms Db666.theta2610_connected_forbids_rot0
#print axioms Db666.theta288_connected_forbids_rot0

-- v3.8 (EdgeChainRealization) axiom audit:
#print axioms Db666.origVert_same_reachable
#print axioms Db666.edgeChainRealization_implies_connected
#print axioms Db666.c5_isConnectedGraph
#print axioms Db666.c5_connected_from_chains
#print axioms Db666.c5_faceColoring_exists
#print axioms Db666.theta2610_isConnectedGraph
#print axioms Db666.theta288_isConnectedGraph
#print axioms Db666.theta2610_chainRealization_forbids_rot0
#print axioms Db666.theta288_chainRealization_forbids_rot0
#print axioms Db666.theta2610_no_connected_topological_s2_thrackle_fast
#print axioms Db666.theta2610_no_chainRealized_topological_s2_thrackle_fast
#print axioms Db666.theta288_no_connected_topological_s2_thrackle_fast
#print axioms Db666.theta288_no_chainRealized_topological_s2_thrackle_fast

-- Finite encoder, slit disks and composition with the Θ(2,6,10) order prefix.
#print axioms Db666.KPortOrder.prec_iff
#print axioms Db666.KPortOrder.prec_extend
#print axioms Db666.KPortOrder.inArc_sound
#print axioms Db666.KPortOrder.inArc_extend
#print axioms Db666.KStar.star_of_separation
#print axioms Db666.KStar.family_iff
#print axioms Db666.KIntersection.integer_intersection
#print axioms Db666.KIntersection.k2_extension
#print axioms Db666.D2Chord.chords_correct
#print axioms Db666.D2Chord.meetsChord_iff
#print axioms Db666.D2Chord.query_correct
#print axioms Db666.D2Intervals.query_iff_inArc
#print axioms Db666.D2Intervals.guarded_same_edge
#print axioms Db666.D2Pair.chord_from_slit
#print axioms Db666.D2Pair.Route.emit_iff
#print axioms Db666.D2Pair.Leg.exterior_nearest
#print axioms Db666.D2Pair.extend_star
#print axioms Db666.D2Pair.star_independent
#print axioms Db666.Theta2610Encoder.laws_of_readings

-- D2-01. Finite incidences, oriented gluing, clockwise slots and signs.
#print axioms Db666.D2Incidence.Cut.encounters
#print axioms Db666.D2Incidence.Cut.external_finite
#print axioms Db666.D2Incidence.Cut.external_disjoint
#print axioms Db666.D2Incidence.Cut.mode_correct
#print axioms Db666.D2Bands.glue_simple
#print axioms Db666.D2Bands.boundary_simple
#print axioms Db666.D2Bands.boundary_strips
#print axioms Db666.D2Corners.split_cycle
#print axioms Db666.D2Corners.split_coverage
#print axioms Db666.D2Corners.corner_rank_eq
#print axioms Db666.D2Corners.mem_sector_iff
#print axioms Db666.D2Boundary.slot_injective
#print axioms Db666.D2Boundary.slot_surjective
#print axioms Db666.D2Boundary.word_get
#print axioms Db666.D2Boundary.legacyBank_slot
#print axioms Db666.D2Boundary.query_iff_rotated_arc
#print axioms Db666.D2Orientation.path_directions
#print axioms Db666.D2Orientation.reverse_stored
#print axioms Db666.D2Orientation.sgnAlong_eval
#print axioms Db666.D2Orientation.ordAlong_rank
#print axioms Db666.D2Orientation.bankClauses_iff
#print axioms Db666.D2Orientation.mid_fields_iff
#print axioms Db666.D2ThetaRotation.rotation_nodup
#print axioms Db666.D2ThetaRotation.mem_rotation_iff
#print axioms Db666.D2ThetaRotation.origSigmaFin_rotation_iff
#print axioms Db666.D2ThetaRotation.origSigmaFin_corner
