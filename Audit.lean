import GPAM
import Lean.Util.CollectAxioms

/-! Run with `lake env lean Audit.lean` after building GPAM. -/

open Lean

run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut modules : Nat := 0
  let mut declarations : Nat := 0
  let mut theorems : Nat := 0
  for mod in env.header.modules, data in env.header.moduleData do
    if !(`GPAM).isPrefixOf mod.module then continue
    modules := modules + 1
    for ci in data.constants do
      declarations := declarations + 1
      if ci.isTheorem then theorems := theorems + 1
      for ax in ← collectAxioms ci.name do
        unless allowed.contains ax do
          throwError "{ci.name} in {mod.module} depends on {ax}"
  if theorems == 0 then throwError "No imported GPAM theorems found"
  logInfo m!"Checked {declarations} declarations in {modules} GPAM modules ({theorems} theorem declarations including generated lemmas)."

#print axioms GPAM.exists_gpam_blowup_global
#print axioms GPAM.exists_gpam_blowup_localised
#print axioms GPAM.correction_estimates
#print axioms GPAM.jointLayer_log_bound
#print axioms GPAM.modeCoeff_log_bound
#print axioms GPAM.mean_zero_spatial
#print axioms GPAM.TimeSlicing.slicing
#print axioms GPAM.TimeSlicing.embedding
#print axioms GPAM.TimeSlicing.multiplier
#print axioms GPAM.TimeSlicing.local_embedding
#print axioms GPAM.TimeSlicing.strip
#print axioms GPAM.RealBump.spatial_driver
#print axioms GPAM.Six.spatial_estimates
#print axioms GPAM.TimeRegular.time_regularity
#print axioms GPAM.fourier_response
#print axioms GPAM.RealBump.spatial_term_rates
#print axioms GPAM.SourceIntervals.orders
#print axioms GPAM.SpatialDriver.not_spatialLinfty
#print axioms GPAM.Six.spatial_limits
#print axioms GPAM.Six.potential_spatial_limit
#print axioms GPAM.Six.spatial_schauder
#print axioms GPAM.Six.difference_identity
#print axioms GPAM.Six.singular_dt_convergence
#print axioms GPAM.Six.spatial_product
#print axioms GPAM.Six.SpatialProduct.tendsto
#print axioms GPAM.Six.pair_bounds
#print axioms GPAM.Six.Osc.moving_envelope
#print axioms GPAM.Six.Osc.moving_product_order
#print axioms GPAM.Six.Osc.moving_product_envelope
#print axioms GPAM.Six.canonical_density_moving
#print axioms GPAM.Six.Integration.plane_eq
#print axioms GPAM.Six.Integration.actual_integrals
#print axioms GPAM.Six.Integration.RealisesIntegrals.project
#print axioms GPAM.FailsEndpoint.normalized
#print axioms GPAM.FailsEndpoint.driver_growth
#print axioms GPAM.Six.smoothPair_realise
#print axioms GPAM.Six.pairModel_periodic_of_continuous
#print axioms GPAM.Six.renorm_pair
#print axioms GPAM.smoothReaction_bounds
#print axioms GPAM.Flow.exists_global
#print axioms GPAM.global_equation
#print axioms GPAM.Six.CanonicalLift.global_equation
#print axioms GPAM.ClassicalBlowup.global_truncations
#print axioms GPAM.Six.stabilising
#print axioms GPAM.Six.lifted_explosion
#print axioms GPAM.Six.gaussian_heat
#print axioms GPAM.Six.gaussian_left
#print axioms GPAM.Six.Remainder.mixed_noise_difference
#print axioms GPAM.Six.Remainder.mixed_noise_cauchy
#print axioms GPAM.Six.global_bounds
#print axioms GPAM.Six.entire_model
#print axioms GPAM.Six.truncations_agree
#print axioms GPAM.Six.CanonicalLift.tempered
#print axioms GPAM.RealBump.noise_orderTwo
#print axioms GPAM.RealBump.no_orderTwo_endpoint
#print axioms GPAM.Six.singular_integration
#print axioms GPAM.Six.localized_integration
#print axioms GPAM.Moment.decomposition
#print axioms GPAM.Moment.periodic_decomposition
#print axioms GPAM.Moment.periodic_heat_convolution
#print axioms GPAM.Six.unique_smooth_lift_on
#print axioms GPAM.Six.SolvesOn.coordinates
#print axioms GPAM.Six.Modelled.forcing_local
#print axioms GPAM.Six.Modelled.tested_forcing
#print axioms GPAM.Six.ClosedModelled.tested_forcing
#print axioms GPAM.Six.Integration.move_trans
#print axioms GPAM.Six.Integration.consistency
#print axioms GPAM.Six.Integration.projected_iff
#print axioms GPAM.Symbols.Regrading.nested_change
#print axioms GPAM.Six.Nested.reexpand
#print axioms GPAM.Six.Nested.integration
#print axioms GPAM.Six.Nested.stable_nested
#print axioms GPAM.Six.renorm_action
#print axioms GPAM.Six.Osc.small_square
#print axioms GPAM.Six.Osc.perturbed_lift
#print axioms GPAM.Six.Osc.diagonal
#print axioms GPAM.Six.strip_convergence
#print axioms GPAM.Six.admissible_global
#print axioms GPAM.Six.exists_range
#print axioms GPAM.Six.model_convergence
#print axioms GPAM.Six.SmoothWindow.unique
#print axioms GPAM.Six.Solution.mild
#print axioms GPAM.Six.Solution.tested
#print axioms GPAM.RealBump.heat_formula
#print axioms GPAM.Six.MaximalAt.no_continuous_extension
#print axioms GPAM.Six.ReconstructsSolution.unique
#print axioms GPAM.RealBump.weak_heat_limit
#print axioms GPAM.exists_blowup_with_convergent_data
#print axioms GPAM.smooth_mild
#print axioms GPAM.Mild.unique
#print axioms GPAM.ClassicalBlowup.no_mild_extension
#print axioms GPAM.RealBump.noise_not_order_neg_one
#print axioms GPAM.Negative.adjusted_convergence
#print axioms GPAM.Reconstruction.Splits.local_estimate
#print axioms GPAM.Reconstruction.positive_column
#print axioms GPAM.Reconstruction.ColumnConverges.consistent
#print axioms GPAM.RealBump.power_convergence
#print axioms GPAM.PowerSector.uniform_cutoff
#print axioms GPAM.RealBump.decorated_past
#print axioms GPAM.Symbols.Regrading.JetsConvergeOn.uniform_cutoff
#print axioms GPAM.Lift.Grading.exists_unique_jet
#print axioms GPAM.Lift.Grading.jet_smooth
#print axioms GPAM.ClassicalBlowup.pointwise_lift

open GPAM Set Real Filter Topology
open scoped ContDiff

/-- Instantiate the actual moment-cancelling decomposition through degree
three and expose the smooth PDEs for the very same sequence as in the
closure conclusion. No kernel assumptions remain. -/
theorem GPAM.Audit.global_statement :
    ∃ (χ : Moment.Plane → ℝ) (T : ℝ) (g : ℂ → ℂ) (a : ℝ → ℂ) (u : Six.State)
      (d : Negative.Data) (ζ : ℕ → Negative.Field) (κ : ℕ → ℝ)
      (Z : ℕ → Negative.Data) (v : ℕ → Six.State) (U : Six.Jet)
      (x C : Negative.Field),
      let K := Moment.periodize (Moment.remainder χ)
      let G := Moment.periodize (Moment.localKernel χ)
      Moment.Cutoff χ ∧ Moment.periodize Moment.heat.uncurry = G + K ∧
      (∀ m n, 2*m+n ≤ 3 → Moment.moment χ m n = 0) ∧
      Six.Remainder K ∧ Six.BoundedPartials K ∧
      0 < T ∧ ContDiff ℝ ∞ g ∧
      (∀ j : ℕ, ∃ B : ℝ, ∀ z, ‖iteratedFDeriv ℝ j g z‖ ≤ B) ∧
      ContDiff ℝ ∞ a ∧ Function.Periodic a (2*π) ∧ u 0 = a ∧
      (∀ ε : ℝ, 0 < ε → ∃ B : ℝ, 0 < B ∧ Negative.Tested (fun _ => d.noise) (-1-ε) B) ∧
      SpatialDriver d.noise x T ∧ FailsEndpoint d.noise T ∧
      (∃ B : ℝ, ∀ t ∈ Ico 0 T, ∀ y, ‖u t y - Real.exp ((T-t)⁻¹) • direction y‖ ≤ B) ∧
      (∀ M : ℝ, ∀ᶠ t in 𝓝[<] T, ∀ y, M < ‖u t y‖) ∧
      Six.Admissible d K T ∧ Six.SingularIntegration d G T ∧
      Six.SmoothWindow d x C T ∧
      Six.Integration.RealisesIntegrals (Moment.localKernel χ) d.Q x C T ∧
      Six.TemperedModel d ∧ Six.PeriodicModel d ∧ U.u = u ∧ Tendsto κ atTop atTop ∧
      (∀ M : ℝ, ∀ᶠ n in atTop, ∃ t x, M < |ζ n t x|) ∧
      (∀ n, Six.CanonicalLift K (ζ n) (Z n) ∧ Six.TemperedModel (Six.renorm (κ n) (Z n)) ∧
        GlobalEquation (ζ n) (fun _ _ => κ n) g a (v n) ∧
        v n 0 = a ∧ (∃ B L, ReactionBounds (smoothReaction (ζ n) (fun _ _ => κ n) g) B L) ∧
        ∀ S : ℝ, Mild (v n) S a (fun t x =>
          ζ n t x • g (v n t x) - κ n • (fderiv ℝ g (v n t x) (g (v n t x))))) ∧
      ∀ β : ℝ, 1 < β → β < 4/3 →
        (∀ R, Six.StripBounds R d β ∧
          ∀ n, Six.StripBounds R (Six.renorm (κ n) (Z n)) β) ∧
        Six.StripConvergence (fun n => Six.renorm (κ n) (Z n)) d β ∧
        ∀ γ η, β < γ → γ < 4-2*β → 0 < η → η < 2-β →
          Six.LiftedExplosion d x C g a u U T β γ η ∧
          Six.MaximalAt d g a β γ η T U ∧ Six.TestedReconstruction u (U.expand d.Q) γ T ∧
          Six.Integration.TaylorProjection U (Six.force g U)
            (Six.Integration.primitives (Moment.localKernel χ) d.Q x C)
            (Six.duhamel a ((Six.force g U).diagonal x C)) T :=
  GPAM.exists_gpam_blowup_localised

#print axioms GPAM.Audit.global_statement

/- Check the proof paths, ignoring declarations outside the project. This
traversal follows constants in the compiled types and proof terms. The
axiom check above independently follows dependencies outside GPAM too. -/
run_cmd do
  let env ← getEnv
  let mut project : Std.HashSet Name := {}
  for mod in env.header.modules, data in env.header.moduleData do
    if (`GPAM).isPrefixOf mod.module then
      for ci in data.constants do project := project.insert ci.name
  let checks : List (Name × List Name) :=
    [(``GPAM.exists_gpam_blowup_global,
      [``GPAM.Six.spatial_product, ``GPAM.Six.spatial_estimates, ``GPAM.RealBump.spatial_convergence,
       ``GPAM.Six.Remainder.spatial_level, ``GPAM.Six.entire_model,
       ``GPAM.RealBump.spatial_driver, ``GPAM.RealBump.noise_slices,
       ``GPAM.TimeSlicing.testedTwo_of_field, ``GPAM.TimeRegular.noise_smooth,
       ``GPAM.exists_classical_blowup, ``GPAM.Flow.exists_global,
       ``GPAM.smoothReaction_bounds, ``GPAM.FailsEndpoint.driver_growth,
       ``GPAM.Six.Osc.diagonal, ``GPAM.Six.Osc.approximate,
       ``GPAM.Six.singular_integration, ``GPAM.Six.tempered_limit,
       ``GPAM.Six.truncations_agree, ``GPAM.Six.unique_smooth_lift_on,
       ``GPAM.Six.Integration.projected_iff, ``GPAM.Six.maximal_lift,
       ``GPAM.Six.Integration.actual_integrals, ``GPAM.Six.Integration.plane_eq]),
     (``GPAM.Six.Osc.moving_product_envelope, [``GPAM.Six.Osc.moving_square_spatial,
       ``GPAM.Six.spatial_increment_sharp, ``GPAM.Six.Osc.moving_correction]),
     (``GPAM.Six.canonical_density_moving, [``GPAM.Six.Osc.moving_amplitude,
       ``GPAM.Six.Osc.moving_heat_spatial, ``GPAM.Six.Osc.moving_correction,
       ``GPAM.Six.Osc.perturbed_potential, ``GPAM.Six.Osc.moving_rate]),
     (``GPAM.Six.entire_model, [``GPAM.Six.global_bounds, ``GPAM.Six.truncations_agree]),
     (``GPAM.Audit.global_statement,
       [``GPAM.exists_gpam_blowup_global, ``GPAM.Moment.periodic_decomposition,
        ``GPAM.Six.Integration.RealisesIntegrals.project])]
  for (root, expected) in checks do
    let mut pending := [root]
    let mut seen : Std.HashSet Name := {}
    while let name :: rest := pending do
      pending := rest
      if seen.contains name then continue
      seen := seen.insert name
      let info ← getConstInfo name
      for dep in info.getUsedConstantsAsSet do
        if project.contains dep && !seen.contains dep then
          pending := dep :: pending
    for name in expected do
      unless seen.contains name do
        throwError "Review proof map for {root}, expected to find {name}"
    logInfo m!"{root} reaches {seen.size} project declarations including itself."

/- All selected theorem names must survive the export. -/
#check GPAM.ClassicalBlowup.pointwise_lift
#check GPAM.FailsEndpoint.driver_growth
#check GPAM.FailsEndpoint.normalized
#check GPAM.IntegrationBounds.PerScale.tsum_remainder
#check GPAM.IntegrationBounds.coarse_derivative
#check GPAM.IntegrationBounds.fine_of_reexpansion
#check GPAM.IntegrationBounds.lt_ceil
#check GPAM.IntegrationBounds.taylor_coefficient
#check GPAM.Lift.Grading.diagonal_eq
#check GPAM.Lift.Grading.enough_terms
#check GPAM.Lift.Grading.exists_unique_jet
#check GPAM.Lift.Grading.higher_order_vanish
#check GPAM.Lift.Grading.jet_coefficients
#check GPAM.Lift.Grading.jet_smooth
#check GPAM.Moment.periodic_decomposition
#check GPAM.Negative.degree_eq
#check GPAM.PlaneTestTwo.unitTest_of_ball
#check GPAM.PowerSector.uniform_cutoff
#check GPAM.RealBump.counterterm_mul_oscillation
#check GPAM.RealBump.decorated_past
#check GPAM.RealBump.heat_formula
#check GPAM.RealBump.integral_Ff
#check GPAM.RealBump.integral_Ff_sub_c
#check GPAM.RealBump.integral_c_pos
#check GPAM.RealBump.integral_f
#check GPAM.RealBump.integral_f_sq
#check GPAM.RealBump.ne_zero_F
#check GPAM.RealBump.noise_eq
#check GPAM.RealBump.noise_eq_neg_dxx
#check GPAM.RealBump.oscillation_energy
#check GPAM.RealBump.oscillation_mean
#check GPAM.RealBump.renormalised_mean
#check GPAM.RealBump.spatial_driver
#check GPAM.RealBump.spatial_term_rates
#check GPAM.RealBump.weak_heat_limit
#check GPAM.Reconstruction.ColumnConverges.consistent
#check GPAM.Reconstruction.ColumnConverges.polynomial_limit
#check GPAM.Reconstruction.ColumnConverges.testing
#check GPAM.Reconstruction.ColumnConverges.testing_error
#check GPAM.Reconstruction.Reexpands.eq_extend
#check GPAM.Reconstruction.Splits.local_estimate
#check GPAM.Reconstruction.extend_bound_of_fderiv
#check GPAM.Reconstruction.extend_reexpands
#check GPAM.Reconstruction.extend_smooth_target
#check GPAM.Reconstruction.positive_column
#check GPAM.Reconstruction.power_reexpands
#check GPAM.Six.BoundedPartials.zero
#check GPAM.Six.CanonicalLift.tempered
#check GPAM.Six.ClosedModelled.forcing
#check GPAM.Six.ClosedModelled.tested_forcing
#check GPAM.Six.HolderConvergence.limit_bound
#check GPAM.Six.Integration.RealisesIntegrals.project
#check GPAM.Six.Integration.consistency
#check GPAM.Six.Integration.degrees
#check GPAM.Six.Integration.move_self
#check GPAM.Six.Integration.move_trans
#check GPAM.Six.Integration.restrict_move
#check GPAM.Six.Integration.restrict_realise
#check GPAM.Six.Jet.expand_columns
#check GPAM.Six.MaximalAt.no_continuous_extension
#check GPAM.Six.Modelled.forcing_local
#check GPAM.Six.Modelled.tested_forcing
#check GPAM.Six.Modelled.tested_forcing_local
#check GPAM.Six.Nested.diagonal
#check GPAM.Six.Nested.integration
#check GPAM.Six.Nested.nested_truncation
#check GPAM.Six.Nested.reconstruct_nested
#check GPAM.Six.Nested.reexpand
#check GPAM.Six.Nested.restore
#check GPAM.Six.Nested.stable_nested
#check GPAM.Six.Osc.moving_amplitude
#check GPAM.Six.Osc.moving_correction
#check GPAM.Six.Osc.moving_envelope
#check GPAM.Six.Osc.moving_product_envelope
#check GPAM.Six.Osc.moving_product_order
#check GPAM.Six.ReconstructsSolution.unique
#check GPAM.Six.Remainder.mixed_noise_cauchy
#check GPAM.Six.Remainder.mixed_noise_difference
#check GPAM.Six.Remainder.zero
#check GPAM.Six.SchauderConvergence.gradient_time
#check GPAM.Six.Solution.tested
#check GPAM.Six.SolvesOn.coordinates
#check GPAM.Six.SolvesOn.periodic
#check GPAM.Six.SpatialProduct.tendsto
#check GPAM.Six.canonical_density_moving
#check GPAM.Six.degree_gap
#check GPAM.Six.difference_identity
#check GPAM.Six.entire_model
#check GPAM.Six.exists_range
#check GPAM.Six.global_bounds
#check GPAM.Six.localized_integration
#check GPAM.Six.pairModel_periodic_of_continuous
#check GPAM.Six.pair_bounds
#check GPAM.Six.positiveDegree_eq
#check GPAM.Six.potential_spatial_limit
#check GPAM.Six.renorm_action
#check GPAM.Six.renorm_add
#check GPAM.Six.renorm_pair
#check GPAM.Six.renorm_zero
#check GPAM.Six.singular_dt_convergence
#check GPAM.Six.singular_integration
#check GPAM.Six.smoothPair_realise
#check GPAM.Six.spatial_estimates
#check GPAM.Six.spatial_increment_sharp
#check GPAM.Six.spatial_limits
#check GPAM.Six.spatial_product
#check GPAM.Six.spatial_schauder
#check GPAM.Six.spatial_split
#check GPAM.Six.truncations_agree
#check GPAM.Six.unique_smooth_lift_on
#check GPAM.SourceIntervals.after_cutoff_four
#check GPAM.SourceIntervals.orders
#check GPAM.SourceIntervals.overlap
#check GPAM.SourceIntervals.separated
#check GPAM.SourceIntervals.subset_band
#check GPAM.SourceIntervals.support_modeCoeff
#check GPAM.SourceIntervals.tendsto_endpoints
#check GPAM.SourceIntervals.truncations
#check GPAM.SourceIntervals.tsupport_modeCoeff
#check GPAM.SourceIntervals.weight_ne_zero_iff
#check GPAM.SpatialDriver.not_spatialLinfty
#check GPAM.Symbols.Regrading.JetsConverge.uniform_cutoff
#check GPAM.Symbols.Regrading.JetsConvergeOn.uniform_cutoff
#check GPAM.Symbols.Regrading.JetsConvergeOn.uniform_newJet
#check GPAM.Symbols.Regrading.JetsConvergeOn.uniform_of_common_limit
#check GPAM.Symbols.Regrading.diagonal_coeffs
#check GPAM.Symbols.Regrading.nested_change
#check GPAM.Symbols.Regrading.nested_cutoff
#check GPAM.Symbols.Regrading.nested_threshold
#check GPAM.Symbols.Regrading.noise_degree_le
#check GPAM.Symbols.Regrading.regrade_bijective
#check GPAM.Symbols.Regrading.regrade_graft
#check GPAM.Symbols.Regrading.regrade_integration
#check GPAM.Symbols.Regrading.transport_comp
#check GPAM.Symbols.Regrading.transport_consistency
#check GPAM.Symbols.Regrading.transport_graft
#check GPAM.Symbols.Regrading.transport_id
#check GPAM.Symbols.Symbol.degree_integrate
#check GPAM.Symbols.Symbol.degree_mono_noise
#check GPAM.Symbols.Symbol.finite_degree_lt
#check GPAM.Symbols.Symbol.ncard_negative
#check GPAM.Symbols.Symbol.noise_degree_gt_neg_two
#check GPAM.Symbols.Symbol.noise_degree_irrational
#check GPAM.Symbols.Symbol.noise_degree_nonpos_iff
#check GPAM.TimeRegular.primitive_smooth
#check GPAM.TimeRegular.time_regularity
#check GPAM.TimeSlicing.distribution_apply
#check GPAM.TimeSlicing.distribution_rescaled
#check GPAM.TimeSlicing.embedding
#check GPAM.TimeSlicing.embedding_smooth
#check GPAM.TimeSlicing.integrable_rescaled
#check GPAM.TimeSlicing.local_embedding
#check GPAM.TimeSlicing.multiplier
#check GPAM.TimeSlicing.slicing
#check GPAM.TimeSlicing.slicing_field
#check GPAM.TimeSlicing.strip
#check GPAM.TimeSlicing.uniform
#check GPAM.adjustedPotential_zero
#check GPAM.card_weight_ne_zero_le
#check GPAM.correction_estimates
#check GPAM.decorated_diagonal
#check GPAM.exists_blowup_with_convergent_data
#check GPAM.exists_classical_blowup
#check GPAM.exists_gpam_blowup_global
#check GPAM.exists_gpam_blowup_localised
#check GPAM.fourier_response
#check GPAM.hasCompactSupport_psi
#check GPAM.jointLayer_log_bound
#check GPAM.mean_zero_spatial
#check GPAM.modeCoeff_log_bound
#check GPAM.psi_nonneg
#check GPAM.psi_pos
#check GPAM.sum_weight_sq_logb
#check GPAM.tsum_psi_sq
#check GPAM.weight_frequency_bounds
