module

public import GaussCircle.Patches
public import GaussCircle.Dual.LongCount

/-! Alternative route to Theorem 1. Reuse Wang below p = 0.6255 and
the critical cubic moment for small m. Increase ξ by 9/5000 in the two
middle sieves. The projection input is required at these new lengths. -/
@[expose] public noncomputable section
namespace GaussCircle

theorem radius_of_adjusted
    (wa : Dual.Wang.Proposition21)
    (levels : Dual.Longer.ProjectedLevels)
    (gm : Cubic.Moment)
    (std : Standard.Estimate)
    (arcs : Sampling.PointArcs)
    (d12 : Sampling.MomentEstimate .twelve)
    (d8 : Sampling.MomentEstimate .eight)
    (d10 : Sampling.MomentEstimate .ten) : RadiusBound := by
  apply squared_iff_radius.mp
  apply Prefix.disk_of_retained (by norm_num [θ])
  have sieve := Dual.Wang.lemma22_of_prop21 wa
  have count := Dual.Longer.arithmetic_pairs
  exact retained_of_sieves (Dual.Low.of_wang sieve)
    (Dual.Longer.wang_result sieve count)
    (Dual.Longer.middle_result wa levels count)
    (small_m_of_cubic gm) gm std
    (Sampling.sample_of_inputs (Sampling.arcs_of_points arcs)
      (Sampling.norms_of_moment d12) (Sampling.norms_of_moment d8) (Sampling.norms_of_moment d10))

theorem radius_of_adjusted_patches
    (wa : Dual.Wang.Proposition21)
    (levels : Dual.Longer.ProjectedLevels)
    (gm : Cubic.Moment)
    (std : Standard.Estimate)
    (arcs : Sampling.PointArcs)
    (d12 : Sampling.MomentEstimate .twelve)
    (d8 : Sampling.MomentEstimate .eight)
    (third : Sampling.ThirdTransform)
    (direction : ∃ C : ℝ, 0 < C ∧ Arc.Horizontal.Directional C)
    (patches : Sampling.EnvelopeInputs) : RadiusBound :=
  radius_of_adjusted wa levels gm std arcs d12 d8
    (Sampling.tenth_of_patches third (Sampling.local_of_envelope patches) direction)

end GaussCircle
