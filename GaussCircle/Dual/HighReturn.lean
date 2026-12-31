module

public import GaussCircle.Dual.HighBand

/-! Return from the stationary approximation of each high-band row to the
Fourier columns, retaining the frequency-dependent clipping of the shifts. -/
@[expose] public noncomputable section
namespace GaussCircle.Dual.Pair.High
open Finset CommonPrime MonomialSpacing

variable {T z K r E : ℝ} {H q i : ℕ}

/-- Align the whole column at each frequency before interchanging the sums. -/
private theorem align_columns (T z K : ℝ) (H q i : ℕ) :
    ∃ b : ℕ → ℂ, (∀ v, ‖b v‖ = 1) ∧
      bandMass T z K H q i =
        ‖∑ p ∈ rectangle z K, ∑ v ∈ frequencies q i, b v * original T H p v‖ := by
  let S (v : ℕ) := ∑ p ∈ rectangle z K, original T H p v
  choose b hb he using fun v => Complex.exists_norm_eq_mul_self (S v)
  refine ⟨b,hb,?_⟩
  rw [sum_comm]
  simp only [← mul_sum]
  change bandMass T z K H q i = ‖∑ v ∈ frequencies q i, b v * S v‖
  simp only [← he, ← Complex.ofReal_sum, Complex.norm_real,
    Real.norm_of_nonneg (sum_nonneg fun _ _ => norm_nonneg _)]
  rw [bandMass, frequencies, sum_image (by intro a _ b _ h; exact Nat.succ.inj h)]
  simp only [column, windowBox, predicted, S, rectangle, original, sum_product]

private theorem sum_sites (q i : ℕ) (r : ℝ) (f : Site → ℂ) :
    ∑ s ∈ sites q i r, f s =
      ∑ v ∈ frequencies q i, ∑ t ∈ shifts r ((2:ℝ)^i) v, f (v,t) := by
  simp only [sites, shifts, sum_filter, sum_product]

/-- Charge one error per row and frequency, independently of the number of
stationary shifts that survive the clip. -/
theorem return_rows (zp : 0 < z) (kp : 0 < K) (ep : 0 ≤ E)
    (row : ∀ p ∈ rectangle z K, ∀ v ∈ frequencies q i,
      ‖original T H p v - osc (-1/8) *
        (∑ t ∈ shifts r ((2:ℝ)^i) v, term T H p (v,t))‖ ≤ E) :
    ∃ b : ℕ → ℂ, (∀ v, ‖b v‖ ≤ 1) ∧
      bandMass T z K H q i ≤ ‖mainSum T z K r H q i b‖ + 4*10^12*z*K*(2:ℝ)^i*E := by
  obtain ⟨b,hb,hm⟩ := align_columns T z K H q i
  refine ⟨b,fun v => (hb v).le,?_⟩
  rw [hm, add_comm]
  apply (norm_le_norm_sub_add _ (osc (-1/8) * mainSum T z K r H q i b)).trans
  rw [norm_mul, osc_norm, one_mul]
  refine add_le_add ?_ le_rfl
  rw [mainSum, mul_sum, ← sum_sub_distrib]
  apply le_trans (b := ∑ _p ∈ rectangle z K, ∑ _v ∈ frequencies q i, E)
  · refine (norm_sum_le ..).trans (sum_le_sum fun p hp => ?_)
    rw [sum_sites, mul_sum, ← sum_sub_distrib]
    refine (norm_sum_le ..).trans (sum_le_sum fun v hv => ?_)
    dsimp only
    rw [← mul_sum, mul_left_comm (osc _), ← mul_sub, norm_mul, hb, one_mul]
    exact row p hp v hv
  · have size : ((rectangle z K).card:ℝ) ≤ 2*10^12*z*K := by
      simpa only [rectangle, windowBox, card_product, Nat.card_Ico, show 2*1-1=1 by rfl,
        Nat.cast_mul, Nat.cast_one, mul_one] using windowBox_card zp kp 1
    have freq : ((frequencies q i).card:ℝ) ≤ 2*(2:ℝ)^i :=
      (Nat.cast_le.mpr card_image_le).trans (fourierSlice_card q i)
    simp only [sum_const, nsmul_eq_mul]
    calc
      _ ≤ 2*10^12*z*K*(2*(2:ℝ)^i*E) := by gcongr
      _ = _ := by ring

end GaussCircle.Dual.Pair.High
