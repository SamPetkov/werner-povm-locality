import WernerPovmLhv

-- Complete 100% axiom audit of every public theorem across all modules of WernerPovmLhv.

-- Q5.lean (9 theorems)
#print axioms WernerPovmLhv.Q5.toReal_zero
#print axioms WernerPovmLhv.Q5.toReal_one
#print axioms WernerPovmLhv.Q5.toReal_ofRat
#print axioms WernerPovmLhv.Q5.toReal_add
#print axioms WernerPovmLhv.Q5.toReal_sub
#print axioms WernerPovmLhv.Q5.toReal_neg
#print axioms WernerPovmLhv.Q5.toReal_mul
#print axioms WernerPovmLhv.Q5.isPosBool_sound
#print axioms WernerPovmLhv.Q5.isNonnegBool_sound

-- I60Design.lean (14 theorems)
#print axioms WernerPovmLhv.Z5.toReal_zero
#print axioms WernerPovmLhv.Z5.toReal_add
#print axioms WernerPovmLhv.Z5.toReal_sub
#print axioms WernerPovmLhv.Z5.toReal_mul
#print axioms WernerPovmLhv.Z5.isPosBool_sound
#print axioms WernerPovmLhv.Z5.isNonnegBool_sound
#print axioms WernerPovmLhv.i60_length
#print axioms WernerPovmLhv.i60_all_distinct
#print axioms WernerPovmLhv.i60_all_SO3
#print axioms WernerPovmLhv.i60_b5_monomial_coeffs_zero
#print axioms WernerPovmLhv.quadSumReal_eq
#print axioms WernerPovmLhv.i60_exact_2design_offdiag
#print axioms WernerPovmLhv.i60_exact_2design_diag_diff
#print axioms WernerPovmLhv.i60_exact_2design_all5

-- PolytopeQ122.lean (14 theorems)
#print axioms WernerPovmLhv.q122_all_240_faces_contain_ball
#print axioms WernerPovmLhv.q122_all_240_faces_contain_scaled_ball
#print axioms WernerPovmLhv.q122_all_240_faces_supporting
#print axioms WernerPovmLhv.q122_antipodal
#print axioms WernerPovmLhv.q122_counts
#print axioms WernerPovmLhv.q122_all_verts_distinct
#print axioms WernerPovmLhv.q122_all_240_faces_exact_three_incident
#print axioms WernerPovmLhv.q122_closed_oriented_surface
#print axioms WernerPovmLhv.halfspace_contains_unit_ball
#print axioms WernerPovmLhv.halfspace_contains_scaled_ball
#print axioms WernerPovmLhv.scaled_finite_vertex_povm_reduction
#print axioms WernerPovmLhv.convex_combination_lhv_lift
#print axioms WernerPovmLhv.scaled_lhv_postprocessing_arbitrary_povm
#print axioms WernerPovmLhv.werner_lhv_white_noise_mix

-- CoupledLhv.lean (20 theorems)
#print axioms WernerPovmLhv.werner_singlet_born_rule
#print axioms WernerPovmLhv.tau_symmetric_expectation_decomp
#print axioms WernerPovmLhv.simplex_proj_valid
#print axioms WernerPovmLhv.alice_bob_quad_trace_pairing
#print axioms WernerPovmLhv.alice_quad_frob_bound
#print axioms WernerPovmLhv.frob_rotation_invariance_3x3
#print axioms WernerPovmLhv.alice_rotated_quad_bounds
#print axioms WernerPovmLhv.bob_rotated_quad_bounds
#print axioms WernerPovmLhv.alice_rotated_dipole_bounds
#print axioms WernerPovmLhv.bob_rotated_dipole_bounds
#print axioms WernerPovmLhv.coupled_lhv_rank1_absorption
#print axioms WernerPovmLhv.coupled_lhv_reproduces_werner_born_rule
#print axioms WernerPovmLhv.repaired_visibility_exact_bound
#print axioms WernerPovmLhv.independent_pullback_preserves_lhv_validity
#print axioms WernerPovmLhv.bob_dual_feature_transport
#print axioms WernerPovmLhv.alice_inverse_moment_transport
#print axioms WernerPovmLhv.bob_quad_form_eq_B5
#print axioms WernerPovmLhv.quad_form_transpose_action
#print axioms WernerPovmLhv.conj_preserves_symm_traceless
#print axioms WernerPovmLhv.arbitrary_povm_werner_locality_from_extreme_orbit_lhv
