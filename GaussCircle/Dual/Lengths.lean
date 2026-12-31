module

public import GaussCircle.Dual.Rectangle
public import GaussCircle.SmallHSecond

/-! Rounding J and evaluating the common variation bounds at the
physical scales used on pages 25 and 27. -/
@[expose] public noncomputable section
namespace GaussCircle.Dual

theorem of_block {T : ℝ} (b : Block T) (ht : 4 ≤ T) {H : ℕ} (hh : b.H = H) :
    Rectangle T (T^b.p) (T^(b.p-b.m)) H := by
  have ht' : 0 < T := by linarith
  refine ⟨ht',by positivity,by positivity,?_⟩
  rw [← hh, mul_comm T, SmallH.HT_eq b ht, ← Real.rpow_add ht',
    ← Real.rpow_mul_natCast ht'.le]
  congr 1
  push_cast
  ring

theorem scaled_power {T p m j C : ℝ} {J n : ℕ} (ht : 1 ≤ T)
    (hJ : (J : ℝ) ≤ C*T^j) (hc : 0 ≤ C) (h : p+(j-(p-m))*n ≤ 0) :
    T^p*((J : ℝ)/T^(p-m))^n ≤ C^n := by
  have h0 : 0 < T := by linarith
  calc
    _ ≤ T^p*(C*T^j/T^(p-m))^n := by gcongr
    _ = C^n * T^(p+(j-(p-m))*n) := by
      rw [mul_div_assoc, ← Real.rpow_sub h0, mul_pow, Real.rpow_add h0,
        Real.rpow_mul_natCast h0.le]
      ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity)
      (Real.rpow_le_one_of_one_le_of_nonpos ht h)

def sixthLength (T p m : ℝ) := ⌈T^(ξ p - m)⌉₊
def cubicLength (T p m : ℝ) := ⌊T^(x p m)⌋₊

theorem sixth_bounds {T p m : ℝ} (ht : 1 ≤ T) (hp : 0.6255 ≤ p) (hm : m ≤ 1/2) :
    1 ≤ sixthLength T p m ∧ T^(ξ p-m) ≤ sixthLength T p m ∧
      (sixthLength T p m : ℝ) ≤ 2*T^(ξ p-m) := by
  have h : 1 ≤ T^(ξ p-m) := Real.one_le_rpow ht (by unfold ξ; linarith)
  have h₁ := Nat.le_ceil (T^(ξ p-m))
  exact ⟨by exact_mod_cast h.trans h₁, h₁, by
    unfold sixthLength
    linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ T^(ξ p-m))]⟩

theorem cubic_bounds {T p m : ℝ} (ht : 1 ≤ T) (hp : 9/14 ≤ p) (hm : m ≤ m₀ p) :
    1 ≤ cubicLength T p m ∧ T^(x p m)/2 ≤ cubicLength T p m ∧
      (cubicLength T p m : ℝ) ≤ T^(x p m) := by
  have h : 1 ≤ T^(x p m) := Real.one_le_rpow ht (by
    unfold m₀ θ at hm
    unfold x
    linarith)
  have hj := (Nat.one_le_floor_iff _).mpr h
  have hj' : (1:ℝ) ≤ ⌊T^(x p m)⌋₊ := by exact_mod_cast hj
  exact ⟨hj, by unfold cubicLength; linarith [Nat.lt_floor_add_one (T^(x p m))],
    Nat.floor_le (by linarith)⟩

theorem sixth_scale {T p m : ℝ} {H : ℕ} (ht : 1 ≤ T) (hp : 0.6255 ≤ p) (hm : m ≤ 1/2)
    (R : Rectangle T (T^p) (T^(p-m)) H)
    {s : ℕ × ℕ} (hs : s ∈ sites H (band (T^(p-m)))) :
    amplitude T s * ((sixthLength T p m:ℝ)/s.2)^7 ≤ 2*(100^7*2^7) := by
  apply R.variation_scale hs
  apply scaled_power ht (sixth_bounds ht hp hm).2.2 (by norm_num)
  unfold ξ
  push_cast
  linarith

theorem cubic_scale {T p m : ℝ} {H : ℕ} (ht : 1 ≤ T) (hp : 9/14 ≤ p) (hm : m ≤ m₀ p)
    (R : Rectangle T (T^p) (T^(p-m)) H)
    {s : ℕ × ℕ} (hs : s ∈ sites H (band (T^(p-m)))) :
    amplitude T s * ((cubicLength T p m:ℝ)/s.2)^4 ≤ 2*(100^4*1^4) := by
  apply R.variation_scale hs
  have h := (cubic_bounds ht hp hm).2.2
  rw [← one_mul (T^(x p m))] at h
  apply scaled_power ht h (by norm_num)
  unfold x
  push_cast
  linarith

end GaussCircle.Dual
