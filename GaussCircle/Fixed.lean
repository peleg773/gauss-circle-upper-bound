module

public import GaussCircle.UnweightedPatch
public import GaussCircle.CubicFixedRows

/-! The adjusted theorem requires only unweighted moments for the cubic
sum of Lemma 8 and for the three maximal sums of §§7.5–7.6. -/
@[expose] public noncomputable section
namespace GaussCircle

theorem radius_of_fixed
    (wa : Dual.Wang.Proposition21)
    (levels : Dual.Longer.ProjectedLevels)
    (gm : Cubic.Fixed.Estimate)
    (std : Standard.Estimate)
    (arcs : Sampling.PointArcs)
    (d12 : Sampling.UnweightedMoment .twelve)
    (d8 : Sampling.UnweightedMoment .eight)
    (d10 : Sampling.UnweightedMoment .ten) : RadiusBound := by
  apply squared_iff_radius.mp
  apply Prefix.disk_of_retained (by norm_num [θ])
  have sieve := Dual.Wang.lemma22_of_prop21 wa
  have count := Dual.Longer.arithmetic_pairs
  have cub := Cubic.Fixed.blocks gm
  have norms {o : Sampling.Order} (d : Sampling.UnweightedMoment o) :=
    Sampling.norms_of_moment ((Sampling.moment_iff_unweighted o).mpr d)
  exact retained_of_cubic_range (Dual.Low.of_wang sieve)
    (Dual.Longer.wang_result sieve count)
    (Dual.Longer.middle_result wa levels count)
    (small_m_of_range cub) cub std
    (Sampling.sample_of_inputs (Sampling.arcs_of_points arcs)
      (norms d12) (norms d8) (norms d10))

end GaussCircle
