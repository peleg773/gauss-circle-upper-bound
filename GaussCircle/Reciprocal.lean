module

public import GaussCircle.Prefix
public import GaussCircle.Reduction
public import GaussCircle.Recovery.FejerRecovery

/-! Section 1. The closed disk reduction uses the character hyperbola
identity and dyadic Fejér majorants, including at integral squared radii. -/
@[expose] public noncomputable section
namespace GaussCircle

theorem reciprocal_reduction : ReciprocalReduction := by
  intro η hη
  obtain ⟨A, hA, h⟩ := ShortShift.Revision04.FejerRecovery.fourier_recovery
    (θ := θ) (by norm_num [θ]) η hη
  refine ⟨A, hA, fun T hT B hB bound => ?_⟩
  rw [← Prefix.discrepancy_eq]
  apply h T (by linarith) B hB
  intro f b hb
  rw [Prefix.prefix_eq f b (by linarith) hb]
  apply bound

theorem squared_of_estimates (est : AnalyticEstimates) : SquaredBound :=
  squared_of_inputs reciprocal_reduction est

/-- Proposed Theorem 1, conditional on the reciprocal sum estimates in §7. -/
theorem radius_of_estimates (est : AnalyticEstimates) : RadiusBound :=
  squared_iff_radius.mp (squared_of_estimates est)

end GaussCircle
