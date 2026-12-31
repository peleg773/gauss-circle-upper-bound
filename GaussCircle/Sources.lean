module

public import GaussCircle.SampleTotal
public import GaussCircle.SamplePoints
public import GaussCircle.SampleTransfer
public import GaussCircle.Dual.WangDiscrete
public import GaussCircle.Dual.LowTransfer
public import GaussCircle.Dual.HighTransfer
public import GaussCircle.Dual.ProjectionTransfer

/-! Theorem 1 conditional on the remaining exponential sum, sieve,
spacing and moment estimates. The input list is deliberately explicit.
The two occurrences of ExponentPair use different exponent pairs. -/
@[expose] public noncomputable section
namespace GaussCircle

theorem retained_of_sources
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
    (d10 : Sampling.MomentEstimate .ten) : Prefix.RetainedEstimate θ :=
  retained_of_branches (Dual.root_of_exponent hb (by norm_num) (by norm_num))
    (Dual.Wang.lemma22_of_prop21 wa) (Dual.levels_of_caps (Dual.caps_of_projections wa levels))
    (Dual.Pair.nonzero_of_bands (Dual.Pair.High.frequency_bands rs))
    (Dual.root_of_exponent ty (by norm_num) (by norm_num)) gm std
    (Sampling.sample_of_inputs (Sampling.arcs_of_points arcs)
      (Sampling.norms_of_moment d12) (Sampling.norms_of_moment d8) (Sampling.norms_of_moment d10))

/-- Every outstanding hypothesis is an argument, including estimates
from the literature that are not yet formalized in this development. -/
theorem radius_of_sources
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
    (d10 : Sampling.MomentEstimate .ten) : RadiusBound :=
  squared_iff_radius.mp (Prefix.disk_of_retained (by norm_num [θ])
    (retained_of_sources hb wa levels rs ty gm std arcs d12 d8 d10))

/-- Variant using the extended range of Lemma 8 also for m ≤ 0.4.
It needs no Trudgian–Yang input. Guth–Maldague is used in both subranges. -/
theorem radius_of_extended_cubic
    (hb : Dual.ExponentPair (1/100) (14/15))
    (wa : Dual.Wang.Proposition21)
    (levels : Dual.ProjectedLevels)
    (rs : Dual.Pair.RobertSargos)
    (gm : Cubic.Moment)
    (std : Standard.Estimate)
    (arcs : Sampling.PointArcs)
    (d12 : Sampling.MomentEstimate .twelve)
    (d8 : Sampling.MomentEstimate .eight)
    (d10 : Sampling.MomentEstimate .ten) : RadiusBound := by
  apply squared_iff_radius.mp
  apply Prefix.disk_of_retained (by norm_num [θ])
  exact retained_of_small_m (Dual.root_of_exponent hb (by norm_num) (by norm_num))
    (Dual.Wang.lemma22_of_prop21 wa) (Dual.levels_of_caps (Dual.caps_of_projections wa levels))
    (Dual.Pair.nonzero_of_bands (Dual.Pair.High.frequency_bands rs))
    (small_m_of_cubic gm) gm std
    (Sampling.sample_of_inputs (Sampling.arcs_of_points arcs)
      (Sampling.norms_of_moment d12) (Sampling.norms_of_moment d8) (Sampling.norms_of_moment d10))

/-- Both analytic exponent-pair inputs can be avoided. Reuse Wang at a
different shift length below 0.6255 and the extended cubic bound in §7.3. -/
theorem radius_of_sieves
    (wa : Dual.Wang.Proposition21)
    (levels : Dual.ProjectedLevels)
    (rs : Dual.Pair.RobertSargos)
    (gm : Cubic.Moment)
    (std : Standard.Estimate)
    (arcs : Sampling.PointArcs)
    (d12 : Sampling.MomentEstimate .twelve)
    (d8 : Sampling.MomentEstimate .eight)
    (d10 : Sampling.MomentEstimate .ten) : RadiusBound := by
  apply squared_iff_radius.mp
  apply Prefix.disk_of_retained (by norm_num [θ])
  have sieve := Dual.Wang.lemma22_of_prop21 wa
  exact retained_of_ranges (Dual.Low.of_wang sieve) sieve
    (Dual.levels_of_caps (Dual.caps_of_projections wa levels))
    (Dual.Pair.nonzero_of_bands (Dual.Pair.High.frequency_bands rs))
    (small_m_of_cubic gm) gm std
    (Sampling.sample_of_inputs (Sampling.arcs_of_points arcs)
      (Sampling.norms_of_moment d12) (Sampling.norms_of_moment d8) (Sampling.norms_of_moment d10))

end GaussCircle
