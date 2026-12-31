-- Use ordinary imports so private dependencies are present for the
-- project-wide audit below, including the compact Poisson lemma.
import GaussCircle
import Lean.Util.CollectAxioms

open GaussCircle
#print GaussCircle.RadiusBound
#print GaussCircle.ReciprocalReduction
#print GaussCircle.AnalyticEstimates
#print GaussCircle.Branch
#check GaussCircle.radius_of_estimates
#print axioms ShortShift.Revision04.FejerRecovery.fourier_recovery
#print axioms GaussCircle.Prefix.prefix_eq
#print axioms GaussCircle.reciprocal_reduction
#print axioms GaussCircle.radius_of_estimates
#print axioms GaussCircle.disk_finite
#print axioms GaussCircle.Block.mem_indices
#print axioms GaussCircle.Block.mem_harmonics
#print axioms GaussCircle.Block.rho
#print axioms GaussCircle.squared_iff_radius
#print axioms GaussCircle.freezing
#print axioms GaussCircle.inverse_vertical
#print axioms GaussCircle.saddle_scaled
#print axioms GaussCircle.Sieve.integrated
#print axioms GaussCircle.sample_decreases
#print axioms GaussCircle.cutoffs
#print axioms GaussCircle.coverage
#print axioms GaussCircle.radius_of_inputs
#print GaussCircle.Remaining
#print GaussCircle.RemainingEstimates
#check GaussCircle.classical_radius
#check GaussCircle.radius_of_remaining
#print axioms GaussCircle.SmallH.block_theta
#print axioms GaussCircle.classical_radius
#print axioms GaussCircle.outside_remaining
#print axioms GaussCircle.radius_of_remaining
#print axioms GaussCircle.Dual.variation
#print axioms GaussCircle.Dual.rows_of_prefix
#print axioms GaussCircle.Dual.count_projection
#print axioms GaussCircle.Dual.sixth_rows
#print GaussCircle.Sieve.LevelEstimate
#print axioms GaussCircle.Sieve.lemma6_uniform
#print axioms GaussCircle.Envelope.Terminal.three_halves
#print axioms GaussCircle.Envelope.Sites.rectangle
#print axioms GaussCircle.Envelope.Spatial.recurrence
#print axioms GaussCircle.Envelope.Recurrence.iteration
#check GaussCircle.Envelope.Spatial.proposition_two
#print axioms GaussCircle.Envelope.Spatial.proposition_two
#print axioms GaussCircle.Dual.sixth_scale
#print axioms GaussCircle.Dual.cubic_scale
#print axioms GaussCircle.Dual.population
#print axioms GaussCircle.Dual.lower_width
#print axioms GaussCircle.Dual.bracket
#check GaussCircle.Dual.middle
#print axioms GaussCircle.Dual.middle
#check GaussCircle.Cubic.spacing_all
#print axioms GaussCircle.Cubic.spacing_all
#print axioms GaussCircle.Cubic.dual_spacing
#print axioms GaussCircle.Cubic.lemma8_of_46
#check GaussCircle.Dual.transform_rows
#check GaussCircle.Dual.transform_rows_sharp
#check GaussCircle.Dual.Poisson.shifted
#print axioms GaussCircle.Dual.Poisson.reciprocal_stationary_phase
#print axioms GaussCircle.Dual.Poisson.reciprocal_mode
#print axioms GaussCircle.Dual.Poisson.translated
#print axioms GaussCircle.Dual.Poisson.shifted
#print axioms GaussCircle.Dual.Sharp.frequencies_eq
#print axioms GaussCircle.Dual.Sharp.main_norm
#print axioms GaussCircle.Dual.Sharp.single
#print axioms GaussCircle.Dual.width_quarter
#print axioms GaussCircle.Dual.transform_rows_sharp
#print axioms GaussCircle.Dual.stationary
#print axioms GaussCircle.Dual.dualSum_rows
#print axioms GaussCircle.Dual.transform_rows
#print GaussCircle.Dual.ProjectedLevels
#print GaussCircle.Sieve.Separation.Whitney.Projected
#print GaussCircle.Sieve.Separation.Whitney.LongInput
#print GaussCircle.Sieve.Separation.Whitney.ShortInput
#print GaussCircle.Sieve.Separation.Whitney.Tiling
#print GaussCircle.Sieve.Separation.SplitBound
#print axioms GaussCircle.Sieve.Separation.Whitney.expand
#print axioms GaussCircle.Sieve.Separation.Whitney.rect_count
#print axioms GaussCircle.Sieve.Separation.Whitney.cone_plate
#print axioms GaussCircle.Dual.Wang.shear_volume
#print axioms GaussCircle.Dual.Wang.translate_factor
#print axioms GaussCircle.Dual.Wang.product_levels
#print axioms GaussCircle.Sieve.Separation.Whitney.Tiling.localized
#print axioms GaussCircle.Sieve.Separation.Whitney.long_estimate
#print axioms GaussCircle.Sieve.Separation.Whitney.short_estimate
#print axioms GaussCircle.Dual.caps_of_projections
#print GaussCircle.Dual.LocalizedCaps
#print GaussCircle.Sieve.Separation.Whitney.AnalyticCaps
#print GaussCircle.Sieve.Separation.Whitney.Separated
#print GaussCircle.Sieve.Separation.Whitney.pieces
#print GaussCircle.Sieve.Separation.Whitney.tag
#print axioms GaussCircle.Sieve.Separation.Whitney.assigned
#print axioms GaussCircle.Sieve.Separation.Whitney.tag_iff
#print axioms GaussCircle.Sieve.Separation.Whitney.partners
#print axioms GaussCircle.Sieve.Separation.Whitney.Geometry.pairs
#print axioms GaussCircle.Dual.levels_of_caps
#print GaussCircle.Dual.LocalizedLevels
#print GaussCircle.Sieve.Separation.OuterEstimate
#print GaussCircle.Dual.CloseToPower
#print GaussCircle.Dual.ExponentPair
#print axioms GaussCircle.Dual.close_shifted
#print axioms GaussCircle.Dual.band_split
#print axioms GaussCircle.Dual.root_of_exponent
#print GaussCircle.Dual.Wang.Proposition21
#print GaussCircle.Dual.Wang.FiveLevels
#print GaussCircle.Dual.Wang.weyl5
#print axioms GaussCircle.Dual.Wang.slice_levels
#print axioms GaussCircle.Dual.Wang.lemma22_of_prop21
#print GaussCircle.Dual.Wang.Lemma22
#print GaussCircle.Dual.Wang.Discrete
#print GaussCircle.Dual.Pair.High.RowTransform
#print axioms GaussCircle.Dual.Poisson.vanDerCorput_poisson_sharp
#print axioms GaussCircle.Dual.Poisson.negative_fresnel
#print axioms GaussCircle.Dual.Pair.High.Good.poisson
#print axioms GaussCircle.Dual.Pair.High.Good.outer_error
#print axioms GaussCircle.Dual.Pair.High.Interior.estimate
#print axioms GaussCircle.Dual.Pair.High.row_transform
example : GaussCircle.Dual.Pair.High.RowTransform := GaussCircle.Dual.Pair.High.row_transform
#print GaussCircle.Dual.Pair.High.Good
#print GaussCircle.Dual.Pair.High.original
#print GaussCircle.Dual.Pair.High.term
#print GaussCircle.Dual.Pair.RobertSargos
#print GaussCircle.Dual.Pair.reciprocalEighthQuads
#print GaussCircle.Dual.Pair.Eighth.label
#print GaussCircle.Dual.Pair.Eighth.distinct
#print GaussCircle.Dual.Pair.Eighth.DistinctBound
#check GaussCircle.Dual.Pair.Eighth.spacing_iff_distinct
#print axioms GaussCircle.Dual.Pair.Eighth.spacing_iff_energy
#print axioms GaussCircle.Dual.Pair.Eighth.remove_repeats
#print axioms GaussCircle.Dual.Pair.Eighth.spacing_iff_distinct
example : Dual.Pair.RobertSargos ↔ Dual.Pair.Eighth.DistinctBound :=
  Dual.Pair.Eighth.spacing_iff_distinct
#print GaussCircle.Dual.Pair.FrequencyBands
#print GaussCircle.Dual.Pair.BandBound
#print GaussCircle.Dual.Pair.column
#print GaussCircle.Dual.Pair.windowBox
#print GaussCircle.Dual.Pair.predictedShift
#print axioms GaussCircle.Dual.Pair.Oriented.harmonic
#print axioms GaussCircle.Dual.Pair.dyad_rectangle
#print axioms GaussCircle.Dual.Pair.dyad_columns
#print axioms GaussCircle.Dual.Pair.InWindow.curvature_bounds
#print axioms GaussCircle.Dual.Pair.second_band
#print axioms GaussCircle.Dual.Pair.shortExtra_sum
#print axioms GaussCircle.Dual.Pair.include_short
#print axioms GaussCircle.Dual.Pair.stationary_legendre
#print axioms GaussCircle.Dual.Pair.stationaryPoint_phase_normalized
#print axioms GaussCircle.Dual.MonomialSpacing.Bx_rectangle
#print axioms GaussCircle.Dual.MonomialSpacing.Bx_eps
#print axioms GaussCircle.Dual.Pair.grid_sieve
#print axioms GaussCircle.Dual.Pair.scalar_sieve
#print axioms GaussCircle.Dual.Pair.interval_sieve
#print axioms GaussCircle.Dual.Pair.clipped_sieve
#print axioms GaussCircle.Dual.Pair.By_eps
#print axioms GaussCircle.Dual.Pair.High.main_sieve
#print axioms GaussCircle.Dual.Pair.High.return_rows
#print axioms GaussCircle.Dual.Pair.High.frequency_bands
#print axioms GaussCircle.Dual.Pair.nonzero_of_bands
#print GaussCircle.Dual.Pair.NonzeroDyads
#print GaussCircle.Cubic.Moment
#print GaussCircle.Cubic.MomentAt
#print GaussCircle.Standard.Estimate
#print GaussCircle.Sampling.PointArcs
#print GaussCircle.Sampling.Points
#print GaussCircle.Arc.Close
#print axioms GaussCircle.Arc.Grid.exists_grid
#print axioms GaussCircle.Sampling.obtain_cells
#print axioms GaussCircle.Sampling.arcs_of_points
#print GaussCircle.Sampling.Arcs
#print GaussCircle.Sampling.Piece
#print GaussCircle.Sampling.MomentEstimate
#print GaussCircle.Sampling.Order.factor
#print GaussCircle.Sampling.Order.valid
#print GaussCircle.Sampling.Order.power
#print axioms GaussCircle.Sampling.log_scales
#print axioms GaussCircle.Sampling.valid_range
#print axioms GaussCircle.Sampling.norms_of_moment
#print GaussCircle.Sampling.Norms
#print GaussCircle.Arc.norm
#check GaussCircle.radius_of_sources
#check GaussCircle.radius_of_extended_cubic
#print axioms GaussCircle.small_m_of_cubic
#print axioms GaussCircle.radius_of_extended_cubic
#check GaussCircle.radius_of_sieves
#print axioms GaussCircle.Dual.Low.count
#print axioms GaussCircle.Dual.Low.prefix_bound
#print axioms GaussCircle.Dual.Low.of_wang
#print axioms GaussCircle.radius_of_sieves
#check GaussCircle.radius_of_patches
#print GaussCircle.Dual.Longer.ProjectedLevels
#print GaussCircle.Dual.Longer.FifthPairs
#print GaussCircle.Dual.Longer.ξL
#check GaussCircle.radius_of_adjusted
#check GaussCircle.radius_of_adjusted_patches
#print GaussCircle.Sampling.UnweightedMoment
#print GaussCircle.Sampling.UnweightedThird
#check GaussCircle.Arc.abel_section
#check GaussCircle.Arc.peak_le_zero_mask
#check GaussCircle.Arc.norm_le_unweighted
#check GaussCircle.Sampling.moment_iff_unweighted
#check GaussCircle.Sampling.third_iff_unweighted
#check GaussCircle.radius_of_unweighted
#check GaussCircle.radius_of_unweighted_patches
#print GaussCircle.Cubic.Fixed.Estimate
#print GaussCircle.Cubic.Fixed.plain
#print GaussCircle.Cubic.Fixed.tile
#print GaussCircle.Cubic.Fixed.σ
#print GaussCircle.Cubic.Fixed.q
#check GaussCircle.radius_of_fixed
#print GaussCircle.Dual.Wang.EnvelopeInput
#print GaussCircle.Dual.Wang.CapsAt
#print GaussCircle.Dual.Wang.CapMoments
#check GaussCircle.radius_of_localized
#check GaussCircle.Arc.Third.transform
#check GaussCircle.Arc.Third.prefix_transform
#print GaussCircle.Arc.Third.Majorant
#print GaussCircle.Sampling.TransformedPatches
#check GaussCircle.radius_of_transformed
#print axioms GaussCircle.Dual.Poisson.negative_fresnel_uniform
#print axioms GaussCircle.Dual.Pair.High.weighted_correction
#print axioms GaussCircle.Arc.Quadratic.center
#print axioms GaussCircle.Arc.Quadratic.uniform
#print axioms GaussCircle.Arc.Quadratic.integral_eq
#print axioms GaussCircle.Arc.Quadratic.model_estimate
#print axioms GaussCircle.Arc.Third.Data.stationary
#print axioms GaussCircle.Arc.Third.Data.mode_error
#print axioms GaussCircle.Arc.Third.Data.integer_row
#print axioms GaussCircle.Arc.Third.transform
#print axioms GaussCircle.Arc.Third.prefix_rows
#print axioms GaussCircle.Arc.Third.prefix_transform
#print axioms GaussCircle.Arc.Third.bounded_peak
#print axioms GaussCircle.Arc.average_ten
#print axioms GaussCircle.Sampling.third_lengths
#print axioms GaussCircle.Sampling.third_remainder
#print axioms GaussCircle.Sampling.third_of_transformed
#print axioms GaussCircle.radius_of_transformed
#check GaussCircle.Arc.Third.Scales.endpoints
#check GaussCircle.Arc.Third.Scales.poly_eq
#check GaussCircle.Arc.Third.Scales.reduce
#print GaussCircle.Arc.Third.plainCoeff
#print GaussCircle.Arc.Third.StaticMajorant
#print GaussCircle.Sampling.StaticPatches
#check GaussCircle.radius_of_static
#print axioms GaussCircle.Arc.Third.Comparison.counts
#print axioms GaussCircle.Arc.Third.Scales.weight
#print axioms GaussCircle.Arc.Third.Scales.endpoints
#print axioms GaussCircle.Arc.Third.reference_sites
#print axioms GaussCircle.Arc.Third.dualSites_eq
#print axioms GaussCircle.Arc.Third.Scales.poly_eq
#print axioms GaussCircle.Arc.Third.Scales.peak_le
#print axioms GaussCircle.Arc.Horizontal.Multiplier.exp
#print axioms GaussCircle.Arc.Horizontal.Coordinate.mono
#print axioms GaussCircle.Arc.Third.Scales.range
#print axioms GaussCircle.Arc.Third.Scales.z_order
#print axioms GaussCircle.Arc.Third.Scales.residual_multiplier
#print axioms GaussCircle.Arc.Third.Scales.amplitude_multiplier
#print axioms GaussCircle.Arc.Third.Scales.moving_multiplier
#print axioms GaussCircle.Arc.Third.plain_on_patch
#print axioms GaussCircle.Arc.Third.Scales.reduce
#print axioms GaussCircle.Arc.Third.add_majorant
#print axioms GaussCircle.Sampling.transformed_of_static
#print axioms GaussCircle.radius_of_static
#check GaussCircle.Arc.Horizontal.Patch.chart_integral
#check GaussCircle.Sampling.third_transform
#check GaussCircle.Sampling.lemma7_of_plane_and_envelope
#check GaussCircle.radius_of_source_charts
#check GaussCircle.radius_of_charts
#print axioms GaussCircle.Arc.Horizontal.cover_period
#print axioms GaussCircle.Arc.Horizontal.Patch.make_regular
#print axioms GaussCircle.Arc.Horizontal.Patch.chart_integral
#print axioms GaussCircle.Arc.Horizontal.Patch.wide_integral
#print axioms GaussCircle.Arc.Horizontal.Patch.Frame.sites_eq
#print axioms GaussCircle.Arc.Horizontal.Patch.Frame.dominates
#print axioms GaussCircle.Arc.Horizontal.Patch.Frame.mass
#print axioms GaussCircle.Arc.Horizontal.Patch.Frame.average
#print axioms GaussCircle.Arc.Horizontal.aggregate
#print axioms GaussCircle.Sampling.static_patches
#print axioms GaussCircle.Sampling.transformed_patches
#print axioms GaussCircle.Sampling.third_transform
#print axioms GaussCircle.Sampling.lemma7_of_plane_and_envelope
#print axioms GaussCircle.radius_of_source_charts
#print axioms GaussCircle.radius_of_charts
#print GaussCircle.Arc.Horizontal.Plane.Estimate
#check GaussCircle.Arc.Horizontal.Plane.directional
#check GaussCircle.Sampling.tenth_of_plane
#print axioms GaussCircle.Arc.Horizontal.Plane.choose_width
#print axioms GaussCircle.Arc.Horizontal.Plane.project_spectrum
#print axioms GaussCircle.Arc.Horizontal.Plane.line_integrable
#print axioms GaussCircle.Arc.Horizontal.Plane.line_mass
#print axioms GaussCircle.Arc.Horizontal.Plane.synth_spectrum
#print axioms GaussCircle.Arc.Horizontal.Plane.average
#print axioms GaussCircle.Arc.Horizontal.Plane.directional
#print axioms GaussCircle.Sampling.tenth_of_plane
#print axioms GaussCircle.Dual.Wang.CapMoments.bound
#print axioms GaussCircle.Dual.Wang.CapsAt.levels
#print axioms GaussCircle.Dual.Wang.five_of_high
#print axioms GaussCircle.Dual.Wang.prop21_of_fixed
#print axioms GaussCircle.Dual.Wang.fixed_of_envelope
#print axioms GaussCircle.Dual.Wang.prop21_of_envelope
#print axioms GaussCircle.radius_of_localized
#print axioms GaussCircle.Cubic.Smoothing.invWeight_step
#print axioms GaussCircle.Cubic.Smoothing.abel_pow
#print axioms GaussCircle.Cubic.Fixed.of_moment
#print axioms GaussCircle.Cubic.Fixed.margin
#print axioms GaussCircle.Cubic.Fixed.rescaled_tile
#print axioms GaussCircle.Cubic.Fixed.scaled
#print axioms GaussCircle.Cubic.Fixed.gain
#print axioms GaussCircle.Cubic.Fixed.rows
#print axioms GaussCircle.Cubic.Fixed.blocks
#print axioms GaussCircle.radius_of_fixed
#print axioms GaussCircle.Dual.Pair.High.plain_y
#print axioms GaussCircle.Dual.Pair.High.plain_band
#print axioms GaussCircle.Dual.Longer.dyads
#print axioms GaussCircle.Dual.Longer.arithmetic_pairs
#print axioms GaussCircle.radius_of_adjusted
#print axioms GaussCircle.radius_of_adjusted_patches
#print axioms GaussCircle.Arc.abel_section
#print axioms GaussCircle.Arc.peak_le_zero_mask
#print axioms GaussCircle.Arc.norm_le_unweighted
#print axioms GaussCircle.Sampling.moment_iff_unweighted
#print axioms GaussCircle.Sampling.third_iff_unweighted
#print axioms GaussCircle.radius_of_unweighted
#print axioms GaussCircle.radius_of_unweighted_patches
example : Dual.Longer.FifthPairs := Dual.Longer.arithmetic_pairs
#print GaussCircle.Sampling.ThirdTransform
#print GaussCircle.Arc.Horizontal.Directional
#print GaussCircle.Arc.Horizontal.Patch.Regular
#print GaussCircle.Sampling.PatchInputs
#print GaussCircle.Sampling.EnvelopeInputs
#print axioms GaussCircle.Arc.thirdPhase_saddle
#print axioms GaussCircle.Arc.endpoint_count_of_saddle
#print axioms GaussCircle.Arc.interval_endpoint_count
#print axioms GaussCircle.Arc.rational_order
#print axioms GaussCircle.Arc.complete_interval
#print axioms GaussCircle.Arc.Horizontal.cut_moment
#print axioms GaussCircle.Arc.Horizontal.directions
#print axioms GaussCircle.Arc.Horizontal.measurable_maximal
#print axioms GaussCircle.Arc.Horizontal.Patch.plain_integrable
#print axioms GaussCircle.Arc.Horizontal.Patch.maximal_integrable
#print axioms GaussCircle.Arc.Horizontal.Patch.of_envelope
#print axioms GaussCircle.Sampling.local_of_envelope
#print axioms GaussCircle.Sampling.tenth_of_patches
#print axioms GaussCircle.radius_of_patches
#print axioms GaussCircle.SmallH.dualSum_bound
#print axioms GaussCircle.SmallH.Middle.core_bound
#print axioms GaussCircle.SmallH.Middle.outside_bound
#check GaussCircle.SmallH.full_pair
#print axioms GaussCircle.SmallH.full_pair
#print axioms GaussCircle.SmallH.small_h
#print axioms GaussCircle.Sieve.Separation.level_of_separation_eps
#print axioms GaussCircle.Dual.middle_of_sources
#print axioms GaussCircle.Dual.Pair.zero_count
#print axioms GaussCircle.Dual.Pair.arithmetic_pairs
#print axioms GaussCircle.Dual.Wang.of_sources
#print axioms GaussCircle.Dual.block_of_pair
#print axioms GaussCircle.Cubic.rows46
#print axioms GaussCircle.cubic_of_moment
#print axioms GaussCircle.Standard.admissible
#print axioms GaussCircle.Standard.bound
#print axioms GaussCircle.Arc.sampling
#print axioms GaussCircle.Arc.local_of_rectangular
#print axioms GaussCircle.Sampling.Piece.bound
#print axioms GaussCircle.Sampling.contribution
#print axioms GaussCircle.Sampling.sample_of_inputs
#print axioms GaussCircle.radius_of_sources

-- Check the radius statements again with the count and exponent written out.
example : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 2 ≤ r →
    |((Set.ncard {z : ℤ × ℤ | (z.1:ℝ)^2 + (z.2:ℝ)^2 ≤ r^2} : ℕ) : ℝ) -
      Real.pi * r^2| ≤ C * r^(2/3 + ε) :=
  GaussCircle.classical_radius

example
    (hb : Dual.ExponentPair (1/100) (14/15))
    (wa : Dual.Wang.Proposition21)
    (levels : Dual.ProjectedLevels)
    (rs : Dual.Pair.RobertSargos)
    (ty : Dual.ExponentPair (18/199) (593/796))
    (gm : Cubic.Moment)
    (std : Standard.Estimate)
    (arcs : Sampling.PointArcs)
    (d12 : Sampling.MomentEstimate .twelve)
    (d8 : Sampling.MomentEstimate .eight)
    (d10 : Sampling.MomentEstimate .ten) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 2 ≤ r →
    |((Set.ncard {z : ℤ × ℤ | (z.1:ℝ)^2 + (z.2:ℝ)^2 ≤ r^2} : ℕ) : ℝ) -
      Real.pi * r^2| ≤ C * r^(13/21 + ε) :=
  GaussCircle.radius_of_sources hb wa levels rs ty gm std arcs d12 d8 d10

example
    (hb : Dual.ExponentPair (1/100) (14/15))
    (wa : Dual.Wang.Proposition21)
    (levels : Dual.ProjectedLevels)
    (rs : Dual.Pair.RobertSargos)
    (gm : Cubic.Moment)
    (std : Standard.Estimate)
    (arcs : Sampling.PointArcs)
    (d12 : Sampling.MomentEstimate .twelve)
    (d8 : Sampling.MomentEstimate .eight)
    (d10 : Sampling.MomentEstimate .ten) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 2 ≤ r →
    |((Set.ncard {z : ℤ × ℤ | (z.1:ℝ)^2 + (z.2:ℝ)^2 ≤ r^2} : ℕ) : ℝ) -
      Real.pi * r^2| ≤ C * r^(13/21 + ε) :=
  GaussCircle.radius_of_extended_cubic hb wa levels rs gm std arcs d12 d8 d10

example
    (wa : Dual.Wang.Proposition21)
    (levels : Dual.ProjectedLevels)
    (rs : Dual.Pair.RobertSargos)
    (gm : Cubic.Moment)
    (std : Standard.Estimate)
    (arcs : Sampling.PointArcs)
    (d12 : Sampling.MomentEstimate .twelve)
    (d8 : Sampling.MomentEstimate .eight)
    (d10 : Sampling.MomentEstimate .ten) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 2 ≤ r →
    |((Set.ncard {z : ℤ × ℤ | (z.1:ℝ)^2 + (z.2:ℝ)^2 ≤ r^2} : ℕ) : ℝ) -
      Real.pi * r^2| ≤ C * r^(13/21 + ε) :=
  GaussCircle.radius_of_sieves wa levels rs gm std arcs d12 d8 d10

example
    (wa : Dual.Wang.Proposition21)
    (levels : Dual.ProjectedLevels)
    (rs : Dual.Pair.Eighth.DistinctBound)
    (gm : Cubic.Moment)
    (std : Standard.Estimate)
    (arcs : Sampling.PointArcs)
    (d12 : Sampling.MomentEstimate .twelve)
    (d8 : Sampling.MomentEstimate .eight)
    (third : Sampling.ThirdTransform)
    (direction : ∃ C : ℝ, 0 < C ∧ Arc.Horizontal.Directional C)
    (patches : Sampling.EnvelopeInputs) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 2 ≤ r →
    |((Set.ncard {z : ℤ × ℤ | (z.1:ℝ)^2 + (z.2:ℝ)^2 ≤ r^2} : ℕ) : ℝ) -
      Real.pi * r^2| ≤ C * r^(13/21 + ε) :=
  GaussCircle.radius_of_patches wa levels rs gm std arcs d12 d8 third direction patches

example
    (wa : Dual.Wang.Proposition21)
    (levels : Dual.Longer.ProjectedLevels)
    (gm : Cubic.Moment)
    (std : Standard.Estimate)
    (arcs : Sampling.PointArcs)
    (d12 : Sampling.MomentEstimate .twelve)
    (d8 : Sampling.MomentEstimate .eight)
    (d10 : Sampling.MomentEstimate .ten) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 2 ≤ r →
    |((Set.ncard {z : ℤ × ℤ | (z.1:ℝ)^2 + (z.2:ℝ)^2 ≤ r^2} : ℕ) : ℝ) -
      Real.pi * r^2| ≤ C * r^(13/21 + ε) :=
  GaussCircle.radius_of_adjusted wa levels gm std arcs d12 d8 d10

example
    (wa : Dual.Wang.Proposition21)
    (levels : Dual.Longer.ProjectedLevels)
    (gm : Cubic.Moment)
    (std : Standard.Estimate)
    (arcs : Sampling.PointArcs)
    (d12 : Sampling.MomentEstimate .twelve)
    (d8 : Sampling.MomentEstimate .eight)
    (third : Sampling.ThirdTransform)
    (direction : ∃ C : ℝ, 0 < C ∧ Arc.Horizontal.Directional C)
    (patches : Sampling.EnvelopeInputs) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 2 ≤ r →
    |((Set.ncard {z : ℤ × ℤ | (z.1:ℝ)^2 + (z.2:ℝ)^2 ≤ r^2} : ℕ) : ℝ) -
      Real.pi * r^2| ≤ C * r^(13/21 + ε) :=
  GaussCircle.radius_of_adjusted_patches wa levels gm std arcs d12 d8 third direction patches

example
    (wa : Dual.Wang.Proposition21)
    (levels : Dual.Longer.ProjectedLevels)
    (gm : Cubic.Moment)
    (std : Standard.Estimate)
    (arcs : Sampling.PointArcs)
    (d12 : Sampling.UnweightedMoment .twelve)
    (d8 : Sampling.UnweightedMoment .eight)
    (d10 : Sampling.UnweightedMoment .ten) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 2 ≤ r →
    |((Set.ncard {z : ℤ × ℤ | (z.1:ℝ)^2 + (z.2:ℝ)^2 ≤ r^2} : ℕ) : ℝ) -
      Real.pi * r^2| ≤ C * r^(13/21 + ε) :=
  GaussCircle.radius_of_unweighted wa levels gm std arcs d12 d8 d10

example
    (wa : Dual.Wang.Proposition21)
    (levels : Dual.Longer.ProjectedLevels)
    (gm : Cubic.Moment)
    (std : Standard.Estimate)
    (arcs : Sampling.PointArcs)
    (d12 : Sampling.UnweightedMoment .twelve)
    (d8 : Sampling.UnweightedMoment .eight)
    (third : Sampling.UnweightedThird)
    (direction : ∃ C : ℝ, 0 < C ∧ Arc.Horizontal.Directional C)
    (patches : Sampling.EnvelopeInputs) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 2 ≤ r →
    |((Set.ncard {z : ℤ × ℤ | (z.1:ℝ)^2 + (z.2:ℝ)^2 ≤ r^2} : ℕ) : ℝ) -
      Real.pi * r^2| ≤ C * r^(13/21 + ε) :=
  GaussCircle.radius_of_unweighted_patches wa levels gm std arcs d12 d8 third direction patches

example
    (wa : Dual.Wang.Proposition21)
    (levels : Dual.Longer.ProjectedLevels)
    (gm : Cubic.Fixed.Estimate)
    (std : Standard.Estimate)
    (arcs : Sampling.PointArcs)
    (d12 : Sampling.UnweightedMoment .twelve)
    (d8 : Sampling.UnweightedMoment .eight)
    (d10 : Sampling.UnweightedMoment .ten) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 2 ≤ r →
    |((Set.ncard {z : ℤ × ℤ | (z.1:ℝ)^2 + (z.2:ℝ)^2 ≤ r^2} : ℕ) : ℝ) -
      Real.pi * r^2| ≤ C * r^(13/21 + ε) :=
  GaussCircle.radius_of_fixed wa levels gm std arcs d12 d8 d10

example
    (wa : Dual.Wang.EnvelopeInput)
    (levels : Dual.Longer.ProjectedLevels)
    (gm : Cubic.Fixed.Estimate)
    (std : Standard.Estimate)
    (arcs : Sampling.PointArcs)
    (d12 : Sampling.UnweightedMoment .twelve)
    (d8 : Sampling.UnweightedMoment .eight)
    (third : Sampling.UnweightedThird)
    (direction : ∃ C : ℝ, 0 < C ∧ Arc.Horizontal.Plane.Estimate C)
    (patches : Sampling.EnvelopeInputs) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 2 ≤ r →
    |((Set.ncard {z : ℤ × ℤ | (z.1:ℝ)^2 + (z.2:ℝ)^2 ≤ r^2} : ℕ) : ℝ) -
      Real.pi * r^2| ≤ C * r^(13/21 + ε) :=
  GaussCircle.radius_of_localized wa levels gm std arcs d12 d8 third direction patches

example
    (wa : Dual.Wang.EnvelopeInput)
    (levels : Dual.Longer.ProjectedLevels)
    (gm : Cubic.Fixed.Estimate)
    (std : Standard.Estimate)
    (arcs : Sampling.PointArcs)
    (d12 : Sampling.UnweightedMoment .twelve)
    (d8 : Sampling.UnweightedMoment .eight)
    (third : Sampling.TransformedPatches)
    (direction : ∃ C : ℝ, 0 < C ∧ Arc.Horizontal.Plane.Estimate C)
    (patches : Sampling.EnvelopeInputs) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 2 ≤ r →
    |((Set.ncard {z : ℤ × ℤ | (z.1:ℝ)^2 + (z.2:ℝ)^2 ≤ r^2} : ℕ) : ℝ) -
      Real.pi * r^2| ≤ C * r^(13/21 + ε) :=
  GaussCircle.radius_of_transformed wa levels gm std arcs d12 d8 third direction patches

example
    (wa : Dual.Wang.EnvelopeInput)
    (levels : Dual.Longer.ProjectedLevels)
    (gm : Cubic.Fixed.Estimate)
    (std : Standard.Estimate)
    (arcs : Sampling.PointArcs)
    (d12 : Sampling.UnweightedMoment .twelve)
    (d8 : Sampling.UnweightedMoment .eight)
    (third : Sampling.StaticPatches)
    (direction : ∃ C : ℝ, 0 < C ∧ Arc.Horizontal.Plane.Estimate C)
    (patches : Sampling.EnvelopeInputs) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 2 ≤ r →
    |((Set.ncard {z : ℤ × ℤ | (z.1:ℝ)^2 + (z.2:ℝ)^2 ≤ r^2} : ℕ) : ℝ) -
      Real.pi * r^2| ≤ C * r^(13/21 + ε) :=
  GaussCircle.radius_of_static wa levels gm std arcs d12 d8 third direction patches

example : Sampling.ThirdTransform := Sampling.third_transform

example
    (wa : Dual.Wang.EnvelopeInput)
    (levels : Dual.Longer.ProjectedLevels)
    (gm : Cubic.Fixed.Estimate)
    (std : Standard.Estimate)
    (arcs : Sampling.PointArcs)
    (d12 : Sampling.UnweightedMoment .twelve)
    (d8 : Sampling.UnweightedMoment .eight)
    (direction : ∃ C : ℝ, 0 < C ∧ Arc.Horizontal.Plane.Estimate C)
    (patches : Sampling.EnvelopeInputs) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 2 ≤ r →
    |((Set.ncard {z : ℤ × ℤ | (z.1:ℝ)^2 + (z.2:ℝ)^2 ≤ r^2} : ℕ) : ℝ) -
      Real.pi * r^2| ≤ C * r^(13/21 + ε) :=
  GaussCircle.radius_of_charts wa levels gm std arcs d12 d8 direction patches

example
    (hb : Dual.ExponentPair (1/100) (14/15))
    (wa : Dual.Wang.Proposition21)
    (levels : Dual.ProjectedLevels)
    (rs : Dual.Pair.RobertSargos)
    (ty : Dual.ExponentPair (18/199) (593/796))
    (gm : Cubic.Moment)
    (std : Standard.Estimate)
    (arcs : Sampling.PointArcs)
    (d12 : Sampling.MomentEstimate .twelve)
    (d8 : Sampling.MomentEstimate .eight)
    (direction : ∃ C : ℝ, 0 < C ∧ Arc.Horizontal.Plane.Estimate C)
    (patches : Sampling.EnvelopeInputs) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 2 ≤ r →
    |((Set.ncard {z : ℤ × ℤ | (z.1:ℝ)^2 + (z.2:ℝ)^2 ≤ r^2} : ℕ) : ℝ) -
      Real.pi * r^2| ≤ C * r^(13/21 + ε) :=
  GaussCircle.radius_of_source_charts hb wa levels rs ty gm std arcs d12 d8 direction patches

-- Page 23 divides by the square root of KL after taking the maximum.
example (q K L t c : ℝ) : Arc.norm q K L t c =
    (Finset.univ.sup' Finset.univ_nonempty (Arc.size q K L t c)) / Real.sqrt (K*L) := rfl

-- Fail the audit on added axioms or holes in the main proof paths.
run_cmd do
  let permitted := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in #[``GaussCircle.reciprocal_reduction, ``GaussCircle.classical_radius,
      ``GaussCircle.SmallH.full_pair, ``GaussCircle.Envelope.Spatial.proposition_two,
      ``GaussCircle.Dual.Pair.stationary_legendre, ``GaussCircle.Dual.Pair.stationaryPoint_phase_normalized,
      ``GaussCircle.Dual.MonomialSpacing.Bx_eps, ``GaussCircle.Dual.Pair.second_band, ``GaussCircle.Dual.Pair.shortExtra_sum,
      ``GaussCircle.Sieve.Separation.Whitney.rect_count, ``GaussCircle.Sieve.Separation.Whitney.cone_plate,
       ``GaussCircle.Dual.Wang.product_levels, ``GaussCircle.Dual.caps_of_projections,
       ``GaussCircle.Sieve.Separation.Whitney.assigned, ``GaussCircle.Sieve.Separation.Whitney.partners,
      ``GaussCircle.Dual.levels_of_caps, ``GaussCircle.Dual.Pair.clipped_sieve, ``GaussCircle.Dual.Pair.By_eps,
      ``GaussCircle.Dual.Pair.High.main_sieve, ``GaussCircle.Dual.Pair.High.return_rows,
      ``GaussCircle.Dual.Poisson.vanDerCorput_poisson_sharp, ``GaussCircle.Dual.Poisson.negative_fresnel,
      ``GaussCircle.Dual.Pair.Eighth.spacing_iff_energy, ``GaussCircle.Dual.Pair.Eighth.remove_repeats,
      ``GaussCircle.Dual.Pair.Eighth.spacing_iff_distinct,
      ``GaussCircle.Dual.Pair.High.row_transform, ``GaussCircle.Dual.Pair.High.frequency_bands, ``GaussCircle.Dual.Pair.nonzero_of_bands, ``GaussCircle.Dual.Wang.lemma22_of_prop21, ``GaussCircle.Dual.root_of_exponent,
       ``GaussCircle.Dual.Poisson.reciprocal_stationary_phase,
       ``GaussCircle.Dual.Poisson.reciprocal_mode,
       ``GaussCircle.Dual.Poisson.translated,
       ``GaussCircle.Dual.Poisson.shifted,
       ``GaussCircle.Dual.Sharp.frequencies_eq,
       ``GaussCircle.Dual.Sharp.main_norm,
       ``GaussCircle.Dual.Sharp.single,
       ``GaussCircle.Dual.width_quarter,
       ``GaussCircle.Dual.transform_rows_sharp,
       ``GaussCircle.Dual.transform_rows, ``GaussCircle.Sieve.lemma6_uniform, ``GaussCircle.Dual.middle_of_sources,
      ``GaussCircle.Cubic.spacing_all, ``GaussCircle.Cubic.dual_spacing,
      ``GaussCircle.Sampling.norms_of_moment, ``GaussCircle.Sampling.arcs_of_points, ``GaussCircle.Arc.sampling, ``GaussCircle.Arc.local_of_rectangular, ``GaussCircle.Dual.Pair.zero_count, ``GaussCircle.Cubic.rows46,
      ``GaussCircle.Arc.thirdPhase_saddle, ``GaussCircle.Arc.interval_endpoint_count,
      ``GaussCircle.Arc.Horizontal.Patch.plain_integrable, ``GaussCircle.Arc.Horizontal.Patch.maximal_integrable,
      ``GaussCircle.Arc.Horizontal.Patch.of_envelope, ``GaussCircle.Arc.Horizontal.cut_moment,
      ``GaussCircle.Sampling.tenth_of_patches, ``GaussCircle.radius_of_patches,
      ``GaussCircle.small_m_of_cubic, ``GaussCircle.radius_of_extended_cubic,
      ``GaussCircle.Dual.Low.prefix_bound, ``GaussCircle.Dual.Low.count,
      ``GaussCircle.Dual.Low.of_wang, ``GaussCircle.radius_of_sieves,
      ``GaussCircle.Dual.Pair.High.plain_y, ``GaussCircle.Dual.Pair.High.plain_band,
      ``GaussCircle.Dual.Longer.dyads, ``GaussCircle.Dual.Longer.arithmetic_pairs,
      ``GaussCircle.radius_of_adjusted, ``GaussCircle.radius_of_adjusted_patches,
      ``GaussCircle.Arc.abel_section, ``GaussCircle.Arc.peak_le_zero_mask,
      ``GaussCircle.Arc.norm_le_unweighted, ``GaussCircle.Sampling.moment_iff_unweighted,
      ``GaussCircle.Sampling.third_iff_unweighted, ``GaussCircle.radius_of_unweighted,
      ``GaussCircle.radius_of_unweighted_patches, ``GaussCircle.Cubic.Smoothing.invWeight_step, ``GaussCircle.Cubic.Smoothing.abel_pow,
      ``GaussCircle.Cubic.Fixed.of_moment, ``GaussCircle.Cubic.Fixed.margin,
      ``GaussCircle.Cubic.Fixed.rescaled_tile, ``GaussCircle.Cubic.Fixed.scaled,
      ``GaussCircle.Cubic.Fixed.gain, ``GaussCircle.Cubic.Fixed.rows,
      ``GaussCircle.Cubic.Fixed.blocks, ``GaussCircle.radius_of_fixed,
      ``GaussCircle.Dual.Wang.CapMoments.bound, ``GaussCircle.Dual.Wang.CapsAt.levels,
      ``GaussCircle.Dual.Wang.five_of_high, ``GaussCircle.Dual.Wang.prop21_of_fixed,
      ``GaussCircle.Dual.Wang.fixed_of_envelope, ``GaussCircle.Dual.Wang.prop21_of_envelope,
      ``GaussCircle.Arc.Horizontal.Plane.choose_width,
      ``GaussCircle.Arc.Horizontal.Plane.project_spectrum,
      ``GaussCircle.Arc.Horizontal.Plane.line_integrable,
      ``GaussCircle.Arc.Horizontal.Plane.line_mass,
      ``GaussCircle.Arc.Horizontal.Plane.synth_spectrum,
      ``GaussCircle.Arc.Horizontal.Plane.average,
      ``GaussCircle.Arc.Horizontal.Plane.directional,
      ``GaussCircle.Sampling.tenth_of_plane,
      ``GaussCircle.Dual.Poisson.negative_fresnel_uniform,
      ``GaussCircle.Dual.Pair.High.weighted_correction,
      ``GaussCircle.Arc.Quadratic.center,
      ``GaussCircle.Arc.Quadratic.uniform,
      ``GaussCircle.Arc.Quadratic.integral_eq,
      ``GaussCircle.Arc.Quadratic.model_estimate,
      ``GaussCircle.Arc.Third.Data.stationary,
      ``GaussCircle.Arc.Third.Data.mode_error,
      ``GaussCircle.Arc.Third.Data.integer_row,
      ``GaussCircle.Arc.Third.transform,
      ``GaussCircle.Arc.Third.prefix_rows,
      ``GaussCircle.Arc.Third.prefix_transform,
      ``GaussCircle.Arc.Third.bounded_peak,
      ``GaussCircle.Arc.average_ten,
      ``GaussCircle.Sampling.third_lengths,
      ``GaussCircle.Sampling.third_remainder,
      ``GaussCircle.Sampling.third_of_transformed,
      ``GaussCircle.radius_of_transformed,
      ``GaussCircle.Arc.Third.Comparison.counts,
      ``GaussCircle.Arc.Third.Scales.weight,
      ``GaussCircle.Arc.Third.Scales.endpoints,
      ``GaussCircle.Arc.Third.reference_sites,
      ``GaussCircle.Arc.Third.dualSites_eq,
      ``GaussCircle.Arc.Third.Scales.poly_eq,
      ``GaussCircle.Arc.Third.Scales.peak_le,
      ``GaussCircle.Arc.Horizontal.Multiplier.exp,
      ``GaussCircle.Arc.Horizontal.Coordinate.mono,
      ``GaussCircle.Arc.Third.Scales.range,
      ``GaussCircle.Arc.Third.Scales.z_order,
      ``GaussCircle.Arc.Third.Scales.residual_multiplier,
      ``GaussCircle.Arc.Third.Scales.amplitude_multiplier,
      ``GaussCircle.Arc.Third.Scales.moving_multiplier,
      ``GaussCircle.Arc.Third.plain_on_patch,
      ``GaussCircle.Arc.Third.Scales.reduce,
      ``GaussCircle.Arc.Third.add_majorant,
      ``GaussCircle.Sampling.transformed_of_static,
      ``GaussCircle.radius_of_static,
      ``GaussCircle.Arc.Horizontal.cover_period,
      ``GaussCircle.Arc.Horizontal.Patch.make_regular,
      ``GaussCircle.Arc.Horizontal.Patch.chart_integral,
      ``GaussCircle.Arc.Horizontal.Patch.wide_integral,
      ``GaussCircle.Arc.Horizontal.Patch.Frame.sites_eq,
      ``GaussCircle.Arc.Horizontal.Patch.Frame.dominates,
      ``GaussCircle.Arc.Horizontal.Patch.Frame.mass,
      ``GaussCircle.Arc.Horizontal.Patch.Frame.average,
      ``GaussCircle.Arc.Horizontal.aggregate,
      ``GaussCircle.Sampling.static_patches,
      ``GaussCircle.Sampling.transformed_patches,
      ``GaussCircle.Sampling.third_transform,
      ``GaussCircle.Sampling.lemma7_of_plane_and_envelope,
      ``GaussCircle.radius_of_source_charts,
      ``GaussCircle.radius_of_charts,
      ``GaussCircle.radius_of_localized, ``GaussCircle.radius_of_remaining, ``GaussCircle.radius_of_sources] do
    for ax in ← Lean.collectAxioms name do
      unless permitted.contains ax do
        throwError "{name} uses the unapproved axiom {ax}"

-- Cover all imported project modules, including declarations outside the
-- GaussCircle namespace. Also reject a new source file omitted by the root.
set_option maxHeartbeats 3000000 in
run_cmd do
  let env ← Lean.getEnv
  let permitted := #[``propext, ``Classical.choice, ``Quot.sound]
  let names := env.header.moduleNames
  let mut modules : Nat := 0
  let mut checked : Nat := 0
  let mut theorems : Nat := 0
  let mut seen : Lean.NameSet := {}
  for i in [:names.size] do
    let m := names[i]!
    if (`GaussCircle).isPrefixOf m then
      modules := modules + 1
      seen := seen.insert m
      for decl in env.header.moduleData[i]!.constants do
        if decl.isUnsafe then
          throwError "Unsafe project declaration {decl.name}"
        for ax in ← Lean.collectAxioms decl.name do
          unless permitted.contains ax do
            throwError "{m} declaration {decl.name} uses the unapproved axiom {ax}"
        checked := checked + 1
        if decl.isTheorem then theorems := theorems + 1
  for path in ← (System.FilePath.mk "GaussCircle").walkDir do
    if path.extension == some "lean" then
      let m := String.toName (String.intercalate "." (path.withExtension "").components)
      unless seen.contains m do
        throwError "Source module {m} is missing from the root import"
  unless seen.contains `GaussCircle && theorems != 0 do
    throwError "Missing project declarations"
  Lean.logInfo m!"Checked {checked} declarations including {theorems} theorems in {modules} modules."
