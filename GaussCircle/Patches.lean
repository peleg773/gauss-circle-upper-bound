module

public import GaussCircle.Sources
public import GaussCircle.TenthEnvelope
public import GaussCircle.ArcEndpoints

/-! An alternative statement of the reduction. The last argument of
radius_of_sources is here derived from three separate inputs. -/
@[expose] public noncomputable section
namespace GaussCircle

theorem radius_of_patches
    (hb : Dual.ExponentPair (1/100) (14/15))
    (wa : Dual.Wang.Proposition21)
    (levels : Dual.ProjectedLevels)
    (tr : Dual.Pair.High.RowTransform)
    (rs : Dual.Pair.RobertSargos)
    (ty : Dual.ExponentPair (18/199) (593/796))
    (gm : Cubic.Moment)
    (std : Standard.Estimate)
    (arcs : Sampling.PointArcs)
    (d12 : Sampling.MomentEstimate .twelve)
    (d8 : Sampling.MomentEstimate .eight)
    (third : Sampling.ThirdTransform)
    (direction : ∃ C : ℝ, 0 < C ∧ Arc.Horizontal.Directional C)
    (patches : Sampling.EnvelopeInputs) : RadiusBound :=
  radius_of_sources hb wa levels tr rs ty gm std arcs d12 d8
    (Sampling.tenth_of_patches third (Sampling.local_of_envelope patches) direction)

end GaussCircle
