module

public import GaussCircle.Dual.Stationary
public import GaussCircle.Dual.Amplitude

/-! Transfer from the square-root phases to the original four phases.
We keep a uniform error O(T^θ), sufficient for Theorem 1. -/
set_option maxHeartbeats 800000
@[expose] public noncomputable section
namespace GaussCircle.Dual
open Finset

variable {T : ℝ} (b : Block T) {H : ℕ}

/-- The prefactor M/(H√ρ) in the draft. -/
theorem prefactor (hT : 4 ≤ T) :
    T^(b.m-h b.p b.m-b.p/2) = T^(b.m-b.p/2)/b.H := by
  have ht : 0 < T := by linarith
  have he : T^(h b.p b.m) = b.H := by
    rw [h,add_comm,Real.rpow_sub ht,Real.rpow_one,← SmallH.HT_eq b hT,
      mul_div_cancel_right₀ _ ht.ne']
  rw [sub_right_comm,Real.rpow_sub ht,he]

/-- A single choice of dual intervals and bounded coefficients, with
the actual harmonic prefix absorbed into the coefficients. -/
theorem transform_rows (hT : 4 ≤ T) (hh : b.H = H) (hn : b.p-b.m ≤ θ) :
    ∃ (ω : ℝ) (l u : ℕ → ℕ) (a : ℕ → ℂ), |ω| ≤ 1/4 ∧
      (∀ i, ‖a i‖ ≤ 1) ∧
      (∀ i ∈ Ico H (2*H), Ico (l i) (u i) ⊆ band (T^(b.p-b.m))) ∧
      b.S ≤ 52428800000 * T^θ +
        1568 * (T^(b.m-h b.p b.m-b.p/2) * ‖rowSum T ω H l u a‖) := by
  obtain ⟨c,hc,hs⟩ := stationary b hT hn
  obtain ⟨l,u,a,ha,hi,hd⟩ := dualSum_rows b hT hh hc
  refine ⟨c/4,l,u,a,by rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 4)]; gcongr,
    ha,hi,hs.trans (add_le_add le_rfl ?_)⟩
  have hH : 0 < b.H := by linarith [b.Hge]
  apply (mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ 49 / b.H)).trans_eq
  rw [prefactor b hT]
  ring

/-- A uniform bound on the normalized clipped rows. -/
def RowBound (H : ℕ) (B : ℝ) : Prop :=
  ∀ (ω : ℝ), |ω| ≤ 1/4 → ∀ (l u : ℕ → ℕ) (a : ℕ → ℂ), (∀ i, ‖a i‖ ≤ 1) →
    (∀ i ∈ Ico H (2*H), Ico (l i) (u i) ⊆ band (T^(b.p-b.m))) →
    T^(b.m-h b.p b.m-b.p/2) * ‖rowSum T ω H l u a‖ ≤ B

theorem block_of_rows (hT : 4 ≤ T) (hh : b.H = H) (hn : b.p-b.m ≤ θ)
    {ε C : ℝ} (he : 0 ≤ ε) (rows : RowBound b H (C*T^(θ+ε))) :
    b.S ≤ (52428800000+1568*C)*T^(θ+ε) := by
  obtain ⟨ω,l,u,a,hω,ha,hi,hs⟩ := transform_rows b hT hh hn
  have hp := Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ T)
    (by linarith : θ ≤ θ+ε)
  exact hs.trans (by linarith only [hp,rows ω hω l u a ha hi])

end GaussCircle.Dual
