module

public import GaussCircle.Dual.PairGeometry

/-! On a fixed row, the fifth coefficient alone controls the frequency gap. -/

@[expose] public noncomputable section
namespace GaussCircle.Dual.Low
open Finset

private theorem weighted_antitone {T : ℝ} {s t : ℕ × ℕ} (hp : 0 < T)
    (qs : 0 < (s.2:ℝ)) (qt : 0 < (t.2:ℝ)) (eq : s.1 = t.1) (st : (s.2:ℝ) ≤ t.2) :
    (t.2:ℝ) * Pair.ordinate T t 5 ≤ (s.2:ℝ) * Pair.ordinate T s 5 := by
  have square (x : ℕ × ℕ) (qx : 0 < (x.2:ℝ)) :
      Pair.ordinate T x 4 ^ 2 = T * x.1 / (x.2:ℝ)^7 := by
    unfold Pair.ordinate amplitude
    rw [div_pow, Real.sq_sqrt (by positivity)]
    field_simp
  rw [Pair.ordinate_step T t qt 4, Pair.ordinate_step T s qs 4]
  apply le_of_sq_le_sq _ (by unfold Pair.ordinate amplitude; positivity)
  rw [square t qt, square s qs, eq]
  gcongr

theorem gap {T ρ U ω : ℝ} {H J : ℕ} {s t : ℕ × ℕ} (R : Rectangle T ρ U H)
    (hs : s ∈ sites H (band U)) (ht : t ∈ sites H (band U)) (eq : s.1 = t.1)
    (hj : 0 < (J:ℝ)) (scale : U^6 ≤ ρ*(J:ℝ)^6)
    (h : |coeffs T ω s 4 - coeffs T ω t 4| ≤ 2 * ((J:ℝ)^5)⁻¹) :
    |(s.2:ℝ)-t.2| ≤ 10^7 * (J:ℝ) := by
  wlog st : (s.2:ℝ) ≤ t.2 generalizing s t
  · rw [abs_sub_comm]
    exact this ht hs eq.symm (by rwa [abs_sub_comm]) (le_of_not_ge st)
  have hu := R.u
  have hr := R.rho
  have qs := band_pos hu _ (mem_product.mp hs).2
  have qt := band_pos hu _ (mem_product.mp ht).2
  have upper := (band_bounds hu (mem_product.mp ht).2).2
  have diff : Pair.ordinate T s 5 - Pair.ordinate T t 5 ≤ 100 / (J:ℝ)^5 := by
    have e : Pair.ordinate T s 5 - Pair.ordinate T t 5 =
        (256/7) * (coeffs T ω s 4 - coeffs T ω t 4) := by
      norm_num [coeffs, Pair.ordinate, div_eq_mul_inv, mul_inv]; ring
    rw [e, div_eq_mul_inv 100]
    linarith only [(abs_le.mp h).2, show 0 ≤ ((J:ℝ)^5)⁻¹ by positivity]
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr st)]
  apply (mul_le_mul_iff_left₀ (show 0 < ρ/(10*(2*U)^5) by positivity)).mp
  calc
    _ ≤ ((t.2:ℝ)-s.2) * Pair.ordinate T s 5 :=
      mul_le_mul_of_nonneg_left (Pair.ordinate_bounds R hs 5).1 (sub_nonneg.mpr st)
    _ ≤ (t.2:ℝ) * (Pair.ordinate T s 5 - Pair.ordinate T t 5) := by
      rw [sub_mul, mul_sub]
      exact sub_le_sub_left (weighted_antitone R.t qs qt eq st) _
    _ ≤ (t.2:ℝ) * (100 / (J:ℝ)^5) := mul_le_mul_of_nonneg_left diff qt.le
    _ ≤ 2*U * (100 / (J:ℝ)^5) := mul_le_mul_of_nonneg_right upper (by positivity)
    _ ≤ _ := by
      field_simp
      linarith only [scale, pow_pos hu 6]

end GaussCircle.Dual.Low
