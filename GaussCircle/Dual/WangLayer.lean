module

public import GaussCircle.Dual.WangSlice

/-! Integrate the two terms of [Wa, (2.1)] against the smoothed
point density. After Cauchy–Schwarz the decay orders are 15 and 10. -/
set_option maxHeartbeats 1000000
@[expose] public noncomputable section
namespace GaussCircle.Dual.Wang
open MeasureTheory Set Sieve

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}

theorem two_tails (hf : Integrable f μ) (hn : 0 ≤ᵐ[μ] f) {L a b : ℝ}
    (hL : 0 < L) (ha : 0 < a) (hb : 0 < b)
    (mass : ∀ t : ℝ, 0 < t → μ.real {x | t < f x} ≤ L)
    (levels : ∀ t : ℝ, 0 < t → μ.real {x | t < f x} ≤
      L * (tail a 15 t + tail b 10 t)) :
    ∫ x, f x ∂μ ≤ 2*L*(a+b) := by
  obtain ⟨ia,ba⟩ := capped_integral ha (by norm_num : (2:ℝ) ≤ 15)
  obtain ⟨ib,bb⟩ := capped_integral hb (by norm_num : (2:ℝ) ≤ 10)
  rw [hf.integral_eq_integral_meas_lt hn]
  calc
    _ ≤ ∫ t in Ioi 0, L * (capped a 15 t + capped b 10 t) := by
      apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => by positivity)
        ((ia.add ib).const_mul L)
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
      change 0 < t at ht
      simp only [Pi.add_apply]
      by_cases h₁ : t ≤ a
      · apply (mass t ht).trans
        rw [show capped a 15 t = 1 from ite_eq_left h₁]
        exact le_mul_of_one_le_right hL.le (le_add_of_nonneg_right (capped_nonneg hb ht _))
      by_cases h₂ : t ≤ b
      · apply (mass t ht).trans
        rw [show capped b 10 t = 1 from ite_eq_left h₂]
        exact le_mul_of_one_le_right hL.le (le_add_of_nonneg_left (capped_nonneg ha ht _))
      simpa only [capped,h₁,h₂,↓reduceIte] using levels t ht
    _ ≤ _ := by
      rw [integral_const_mul,integral_add ia ib]
      exact (mul_le_mul_of_nonneg_left (add_le_add ba bb) hL.le).trans_eq (by ring)

theorem integrate_levels (hf : Integrable f μ) (hn : 0 ≤ᵐ[μ] f) {J L D Δ B K : ℝ}
    (hJ : 0 < J) (hL : 0 < L) (hD : 0 < D) (hΔ : 0 < Δ) (hB : 0 < B)
    (hK : 0 < K) (mass : ∀ t : ℝ, 0 < t → μ.real {x | t < f x} ≤ L)
    (levels : ∀ t : ℝ, 0 < t → (μ.real {x | t < f x})^2 ≤
      K * J^15 * D * Δ * tails J D t * B) :
    ∫ x, f x ∂μ ≤ 2*J*L * (root 15 (K*(Δ*D*B)) L + root 10 (K*(Δ*B)) L) := by
  have ha : 0 < K*(Δ*D*B) := by positivity
  have hb : 0 < K*(Δ*B) := by positivity
  let a := J * root 15 (K*(Δ*D*B)) L
  let b := J * root 10 (K*(Δ*B)) L
  have ap : 0 < a := mul_pos hJ (root_pos hL ha _)
  have bp : 0 < b := mul_pos hJ (root_pos hL hb _)
  refine (two_tails hf hn hL ap bp mass ?_).trans_eq ?_
  · intro t ht
    rw [mul_add]
    have h₁ : 0 ≤ L * tail a 15 t := by unfold tail; positivity
    have h₂ : 0 ≤ L * tail b 10 t := by unfold tail; positivity
    apply le_of_sq_le_sq _ (add_nonneg h₁ h₂)
    apply (levels t ht).trans
    rw [add_sq]
    have h₃ := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) h₁) h₂
    refine le_trans (b := (L*tail a 15 t)^2 + (L*tail b 10 t)^2) ?_
      (add_le_add_left (le_add_of_nonneg_right h₃) _)
    unfold a b tails
    rw [calibrate hL ha hJ ht (by norm_num),calibrate hL hb hJ ht (by norm_num)]
    norm_num [Real.rpow_ofNat]
    exact le_of_eq (by field_simp)
  · unfold a b
    ring

end GaussCircle.Dual.Wang
