module

public import GaussCircle.Dual.Sieve
public import GaussCircle.Bounds

/-! The actual dual rectangle in §§7.2–7.3. The geometric hypotheses
for both remainder estimates follow from a single size comparison. -/
@[expose] public noncomputable section
namespace GaussCircle.Dual
open Finset Real

def band (U : ℝ) := Icc ⌈U/100⌉₊ ⌊2*U⌋₊

theorem band_bounds {U : ℝ} (hu : 0 < U) {q : ℕ} (hq : q ∈ band U) :
    U/100 ≤ (q:ℝ) ∧ (q:ℝ) ≤ 2*U := by
  obtain ⟨hl,hr⟩ := mem_Icc.mp hq
  exact ⟨(Nat.le_ceil _).trans (Nat.cast_le.mpr hl),
    (Nat.cast_le.mpr hr).trans (Nat.floor_le (by positivity))⟩

theorem band_pos {U : ℝ} (hu : 0 < U) (q : ℕ) (hq : q ∈ band U) : 0 < (q:ℝ) :=
  lt_of_lt_of_le (by positivity) (band_bounds hu hq).1

structure Rectangle (T ρ U : ℝ) (H : ℕ) : Prop where
  t : 0 < T
  rho : 0 < ρ
  u : 0 < U
  identity : ρ^2 = T * H * U

namespace Rectangle

variable {T ρ U : ℝ} {H : ℕ} (R : Rectangle T ρ U H)
include R

theorem size {s : ℕ × ℕ} (hs : s ∈ sites H (band U)) : amplitude T s ≤ 2*ρ := by
  obtain ⟨hh,hq⟩ := mem_product.mp hs
  have h₁ : (s.1:ℝ) ≤ 2*H := by exact_mod_cast (mem_Ico.mp hh).2.le
  have h₂ := (band_bounds R.u hq).2
  have ht := R.t
  have hρ := R.rho
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  calc
    T*s.1*s.2 ≤ T*(2*H)*(2*U) := by gcongr
    _ = (2*ρ)^2 := by rw [mul_pow, R.identity]; ring

theorem variation_scale {s : ℕ × ℕ} (hs : s ∈ sites H (band U)) {J : ℕ} {C : ℝ} {n : ℕ}
    (h : ρ*((J:ℝ)/U)^n ≤ C) :
    amplitude T s * ((J:ℝ)/s.2)^n ≤ 2*(100^n*C) := by
  have hu := R.u
  have hρ := R.rho
  have hq := (band_bounds hu (mem_product.mp hs).2).1
  have hdiv : (J:ℝ)/s.2 ≤ 100*(J/U) := by
    refine (div_le_div_of_nonneg_left (Nat.cast_nonneg J) (by positivity) hq).trans_eq ?_
    field_simp
  calc
    _ ≤ 2*ρ * (100*(J/U))^n :=
      mul_le_mul (R.size hs) (pow_le_pow_left₀ (by positivity) hdiv _) (by positivity) (by positivity)
    _ = 2*(100^n*(ρ*((J:ℝ)/U)^n)) := by rw [mul_pow]; ring
    _ ≤ _ := by gcongr

theorem inverse_powers {s : ℕ × ℕ} (hs : s ∈ sites H (band U)) (n : ℕ) :
    amplitude T s / (s.2:ℝ)^n ≤ 2*ρ*(100/U)^n := by
  have hu := R.u
  have hρ := R.rho
  have hq := (band_bounds hu (mem_product.mp hs).2).1
  have hp : (s.2:ℝ)⁻¹ ≤ 100/U := by
    refine (inv_anti₀ (by positivity) hq).trans_eq ?_
    field_simp
  rw [div_eq_mul_inv, ← inv_pow]
  exact mul_le_mul (R.size hs) (pow_le_pow_left₀ (by positivity) hp _) (by positivity) (by positivity)

theorem box (ω : ℝ) {s : ℕ × ℕ} (hs : s ∈ sites H (band U)) :
    |coeffs T ω s 4| ≤ 2*ρ*(100/U)^5 ∧ |coeffs T ω s 5| ≤ 2*ρ*(100/U)^6 := by
  have ha : 0 ≤ amplitude T s := sqrt_nonneg _
  change |7*amplitude T s/(256*(s.2:ℝ)^5)| ≤ _ ∧
    |(-21)*amplitude T s/(1024*(s.2:ℝ)^6)| ≤ _
  constructor
  · refine le_trans ?_ (R.inverse_powers hs 5)
    rw [abs_of_nonneg (by positivity), ← div_div]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  · refine le_trans ?_ (R.inverse_powers hs 6)
    rw [neg_mul, neg_div, abs_neg, abs_of_nonneg (by positivity), ← div_div]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)

end Rectangle
end GaussCircle.Dual
