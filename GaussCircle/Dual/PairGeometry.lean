/-
Adapted from Marcin Bartosiak's gauss-circle-23-74 (Apache-2.0).
Modified imports, namespaces and statements. See PairProvenance.md.
-/
module

public import GaussCircle.Dual.PairShift

/-! Normalize the Taylor coefficients to a common positive amplitude.
Two successive tests then bound the frequency difference by subtraction. -/

set_option maxHeartbeats 1000000
@[expose] public noncomputable section
namespace GaussCircle.Dual.Pair
open Finset

def ordinate (T : ℝ) (s : ℕ × ℕ) (n : ℕ) := amplitude T s / (s.2:ℝ)^n

def width (ρ U j : ℝ) (n : ℕ) := U^n/(ρ*j^n)

variable {T ρ U ω : ℝ} {H J : ℕ} {s t : ℕ × ℕ}

theorem ordinate_bounds (R : Rectangle T ρ U H) (hs : s ∈ sites H (band U)) (n : ℕ) :
    ρ/(10*(2*U)^n) ≤ ordinate T s n ∧ ordinate T s n ≤ 2*ρ*(100/U)^n := by
  have ht := R.t
  have hu := R.u
  have hr := R.rho
  obtain ⟨hh,hq⟩ := mem_product.mp hs
  have hp := band_pos hu _ hq
  have hl : (H:ℝ) ≤ s.1 := by exact_mod_cast (mem_Ico.mp hh).1
  obtain ⟨hlo,hhi⟩ := band_bounds hu hq
  have ha : ρ/10 ≤ amplitude T s := by
    apply Real.le_sqrt_of_sq_le
    calc
      _ = T*H*(U/100) := by rw [div_pow, R.identity]; ring
      _ ≤ _ := by gcongr
  refine ⟨?_, R.inverse_powers hs n⟩
  rw [← div_div]
  unfold ordinate
  gcongr
  exact Real.sqrt_nonneg _

theorem ordinate_step (T : ℝ) (s : ℕ × ℕ) (hs : 0 < (s.2:ℝ)) (n : ℕ) :
    (s.2:ℝ)*ordinate T s (n+1) = ordinate T s n := by
  unfold ordinate
  rw [pow_succ]
  field_simp

theorem displacement_bound (R : Rectangle T ρ U H) (hs : s ∈ sites H (band U))
    (ht : t ∈ sites H (band U)) (jp : 0 < (J:ℝ)) (ju : (J:ℝ) ≤ 2*U) (n : ℕ)
    (low : |ordinate T t n-ordinate T s n| ≤ 50/(J:ℝ)^n)
    (high : |ordinate T t (n+1)-ordinate T s (n+1)| ≤ 50/(J:ℝ)^(n+1)) :
    |(t.2:ℝ)-s.2| ≤ (2000*2^(n+1))*U*width ρ U J (n+1) := by
  have hu := R.u
  have hr := R.rho
  have qs := band_pos hu _ (mem_product.mp hs).2
  have qt := band_pos hu _ (mem_product.mp ht).2
  have th := (band_bounds hu (mem_product.mp ht).2).2
  have eq : ((t.2:ℝ)-s.2)*ordinate T s (n+1) =
      (ordinate T t n-ordinate T s n)-(t.2:ℝ)*(ordinate T t (n+1)-ordinate T s (n+1)) := by
    rw [mul_sub,ordinate_step T t qt,sub_mul,ordinate_step T s qs]
    ring
  have est : |(t.2:ℝ)-s.2| *(ρ/(10*(2*U)^(n+1))) ≤ 200*U/(J:ℝ)^(n+1) := by
    apply (mul_le_mul_of_nonneg_left (ordinate_bounds R hs (n+1)).1 (abs_nonneg _)).trans
    have pos := (show 0 < ρ/(10*(2*U)^(n+1)) by positivity).trans_le
      (ordinate_bounds R hs (n+1)).1
    rw [← abs_of_pos pos,← abs_mul,eq]
    apply (abs_sub ..).trans
    rw [abs_mul,abs_of_pos qt]
    apply (add_le_add low (mul_le_mul th high (abs_nonneg _) (by positivity))).trans
    rw [pow_succ]
    field_simp
    linarith
  apply (mul_le_mul_iff_left₀ (show 0 < ρ/(10*(2*U)^(n+1)) by positivity)).mp
  apply est.trans_eq
  unfold width
  rw [mul_pow]
  field_simp
  ring


theorem fifth_sixth (h : closePair J (coeffs T ω s) (coeffs T ω t)) :
    |ordinate T t 5-ordinate T s 5| ≤ 50/(J:ℝ)^5 ∧
    |ordinate T t 6-ordinate T s 6| ≤ 50/(J:ℝ)^6 := by
  have h5 : ordinate T t 5-ordinate T s 5 =
      -(256/7)*(coeffs T ω s 4-coeffs T ω t 4) := by
    norm_num [coeffs,ordinate,div_eq_mul_inv,mul_inv]; ring
  have h6 : ordinate T t 6-ordinate T s 6 =
      (1024/21)*(coeffs T ω s 5-coeffs T ω t 5) := by
    norm_num [coeffs,ordinate,div_eq_mul_inv,mul_inv]; ring
  rw [h5,h6,abs_mul,abs_mul,div_eq_mul_inv 50,div_eq_mul_inv 50]
  exact ⟨mul_le_mul (by norm_num) h.2.1 (abs_nonneg _) (by norm_num),
    mul_le_mul (by norm_num) h.2.2 (abs_nonneg _) (by norm_num)⟩

theorem fourth_eq (T ω : ℝ) (s t : ℕ × ℕ) :
    ordinate T t 4-ordinate T s 4 =
      (128/5)*(coeffs T ω s 3-coeffs T ω t 3) := by
  norm_num [coeffs,ordinate,div_eq_mul_inv,mul_inv]; ring

theorem fourth_test (h : |coeffs T ω s 3-coeffs T ω t 3| ≤ ((J:ℝ)^4)⁻¹) :
    |ordinate T t 4-ordinate T s 4| ≤ 50/(J:ℝ)^4 := by
  rw [fourth_eq T ω,abs_mul,div_eq_mul_inv 50]
  exact mul_le_mul (by norm_num) h (abs_nonneg _) (by norm_num)

def E : ℝ := 50*(4*100^4)*2^7
def A : ℝ := 2000*2^5
def F : ℝ := 4*10^13*(100*A)^2

/-- Squaring the fourth ordinate difference gives an integer shift
concentrated near the seventh power of the frequency ratio. -/
theorem nonlinear_shift (R : Rectangle T ρ U H) (hs : s ∈ sites H (band U))
    (ht : t ∈ sites H (band U)) (jp : 0 < (J:ℝ))
    (four : |ordinate T t 4-ordinate T s 4| ≤ 50/(J:ℝ)^4) :
    |(t.1:ℝ)-(s.1:ℝ)*((t.2:ℝ)/s.2)^7| ≤ E*H*J*width ρ U J 5/U := by
  have hu := R.u
  have hr := R.rho
  have tp := R.t
  have qs := band_pos hu _ (mem_product.mp hs).2
  have qt := band_pos hu _ (mem_product.mp ht).2
  have th := (band_bounds hu (mem_product.mp ht).2).2
  have eq : T*((t.1:ℝ)-(s.1:ℝ)*((t.2:ℝ)/s.2)^7) =
      (ordinate T t 4-ordinate T s 4)*(ordinate T t 4+ordinate T s 4)*(t.2:ℝ)^7 := by
    rw [mul_comm (ordinate T t 4-ordinate T s 4),← sq_sub_sq]
    unfold ordinate
    rw [div_pow (amplitude T t), div_pow (amplitude T s)]
    unfold amplitude
    rw [Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
    field_simp
  have pos (x : ℕ × ℕ) : 0 ≤ ordinate T x 4 := by unfold ordinate amplitude; positivity
  have sum : |ordinate T t 4+ordinate T s 4| ≤ 4*ρ*(100/U)^4 := by
    rw [abs_of_nonneg (add_nonneg (pos _) (pos _))]
    linarith only [(ordinate_bounds R hs 4).2,(ordinate_bounds R ht 4).2]
  apply (mul_le_mul_iff_right₀ tp).mp
  rw [← abs_of_pos tp, ← abs_mul,eq,abs_mul,abs_mul,abs_of_pos (pow_pos qt 7),abs_of_pos tp]
  apply (mul_le_mul (mul_le_mul four sum (abs_nonneg _) (by positivity))
    (pow_le_pow_left₀ qt.le th 7) (by positivity) (by positivity)).trans_eq
  unfold E width
  field_simp
  ring_nf
  nlinarith only [R.identity]

end GaussCircle.Dual.Pair
