module

public import GaussCircle.Uniform
public import GaussCircle.SmallHSecond

/-! End-to-end test of the closed disk reduction at the classical cutoff.
The second derivative estimate suffices for the entire retained range here. -/
@[expose] public noncomputable section
namespace GaussCircle

theorem classical_prefix : Prefix.RetainedEstimate (1/3) := by
  intro η hη
  refine ⟨800000, by norm_num, fun T hT f b hb => ?_⟩
  have hσ : θ ≤ 1/3 := by norm_num [θ]
  have ht : 0 ≤ T := by linarith
  have hv := Prefix.valid_mono hT hσ hb
  rw [Prefix.prefix_eq f b ht hv]
  refine (SmallH.block_second _ hT).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by linarith) ?_) (by norm_num))
  linarith [Prefix.cutoff hT hσ hb f]

theorem classical_disk : DiskEstimate (1/3) :=
  Prefix.disk_of_retained (by norm_num) classical_prefix

/-- Unconditional radius estimate from the second derivative test.
The exponent in the proposed theorem is strictly smaller. -/
theorem classical_radius :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 2 ≤ r →
      |error (r^2)| ≤ C * r ^ (2/3 + ε) := by
  change RadiusEstimate (2/3)
  rw [show (2/3 : ℝ) = 2*(1/3) by norm_num]
  exact radius_of_disk classical_disk

end GaussCircle
