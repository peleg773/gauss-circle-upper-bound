module

public import GaussCircle.Fixed
public import GaussCircle.ArcTransference
public import GaussCircle.Dual.WangEnvelope

/-! A version exposing the localized assumptions behind Wang's estimate
and the local tenth moment, with the fixed cubic estimate in §7.3. -/
@[expose] public noncomputable section
namespace GaussCircle

theorem Sampling.tenth_of_plane
    (third : Sampling.ThirdTransform)
    (direction : ∃ C : ℝ, 0 < C ∧ Arc.Horizontal.Plane.Estimate C)
    (patches : Sampling.EnvelopeInputs) : Sampling.MomentEstimate .ten := by
  obtain ⟨C,hC,dir⟩ := direction
  exact Sampling.tenth_of_patches third (Sampling.local_of_envelope patches)
    ⟨C,hC,Arc.Horizontal.Plane.directional dir⟩

theorem radius_of_localized
    (wa : Dual.Wang.EnvelopeInput)
    (levels : Dual.Longer.ProjectedLevels)
    (gm : Cubic.Fixed.Estimate)
    (std : Standard.Estimate)
    (arcs : Sampling.PointArcs)
    (d12 : Sampling.UnweightedMoment .twelve)
    (d8 : Sampling.UnweightedMoment .eight)
    (third : Sampling.UnweightedThird)
    (direction : ∃ C : ℝ, 0 < C ∧ Arc.Horizontal.Plane.Estimate C)
    (patches : Sampling.EnvelopeInputs) : RadiusBound :=
  radius_of_fixed (Dual.Wang.prop21_of_envelope wa) levels gm std arcs d12 d8
    ((Sampling.moment_iff_unweighted _).mp
      (Sampling.tenth_of_plane (Sampling.third_iff_unweighted.mpr third) direction patches))

end GaussCircle
