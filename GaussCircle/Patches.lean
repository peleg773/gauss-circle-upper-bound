module

public import GaussCircle.Sources
public import GaussCircle.TenthEnvelope
public import GaussCircle.ArcEndpoints
public import GaussCircle.Dual.EighthDistinct

/-! An alternative statement of the reduction. The last argument of
radius_of_extended_cubic is here derived from three separate inputs. The spacing
estimate is replaced by an equivalent count of strictly ordered integer quadruples. -/
@[expose] public noncomputable section
namespace GaussCircle

theorem radius_of_patches
    (hb : Dual.ExponentPair (1/100) (14/15))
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
    (patches : Sampling.EnvelopeInputs) : RadiusBound :=
  radius_of_extended_cubic hb wa levels (Dual.Pair.Eighth.spacing_iff_distinct.mpr rs) gm std arcs d12 d8
    (Sampling.tenth_of_patches third (Sampling.local_of_envelope patches) direction)

end GaussCircle
