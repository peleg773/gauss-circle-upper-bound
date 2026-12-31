module

public import GaussCircle.Dual.Lengths

/-! Cardinalities of the arithmetic rectangles, including both endpoints,
and the actual size of the two nonperiodic coefficient intervals. -/
@[expose] public noncomputable section
namespace GaussCircle.Dual
open Finset

theorem band_card {U : ℝ} (hu : 1 ≤ U) :
    U/2 ≤ ((band U).card:ℝ) ∧ ((band U).card:ℝ) ≤ 3*U := by
  have h₁ := Nat.lt_floor_add_one (2*U)
  have h₂ := Nat.ceil_lt_add_one (by linarith : 0 ≤ U/100)
  have h₃ := Nat.floor_le (by linarith : 0 ≤ 2*U)
  have h₄ := Nat.le_ceil (U/100)
  have hle : ⌈U/100⌉₊ ≤ ⌊2*U⌋₊ + 1 := by
    apply (Nat.cast_le (α := ℝ)).mp
    push_cast
    linarith
  rw [band, Nat.card_Icc, Nat.cast_sub hle]
  push_cast
  constructor <;> linarith

theorem population {T p m : ℝ} {H : ℕ} (ht : 1 ≤ T) (hp : m ≤ p)
    (R : Rectangle T (T^p) (T^(p-m)) H) :
    let L : ℝ := (sites H (band (T^(p-m)))).card
    T^(2*p-1)/2 ≤ L ∧ L ≤ 3*T^(2*p-1) := by
  have ht' := R.t
  have he : (H:ℝ)*T^(p-m) = T^(2*p-1) := by
    rw [Real.rpow_sub ht' (2*p) 1, Real.rpow_one, mul_comm (2:ℝ), Real.rpow_mul ht'.le,
      Real.rpow_two, R.identity]
    field_simp
  have hu := Real.one_le_rpow ht (sub_nonneg.mpr hp)
  obtain ⟨hl,hr⟩ := band_card hu
  dsimp only [sites]
  rw [card_product, Nat.card_Ico, show 2*H-H = H by omega, Nat.cast_mul, ← he]
  constructor <;> linarith only [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) H),
    mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (α:=ℝ) H)]

def fifthConstant : ℝ := 2*100^5
def deltaConstant : ℝ := 1 + 2^6*2*100^6

def D (T p m : ℝ) := 2*T^p*(100/T^(p-m))^5
def D' (T p m : ℝ) := 2*T^p*(100/T^(p-m))^6
def delta (T p m : ℝ) := 1 + (sixthLength T p m : ℝ)^6 * D' T p m

theorem width_eq {T : ℝ} (ht : 0 < T) (p m : ℝ) :
    D T p m = fifthConstant * T^(d₅ p m) := by
  unfold D fifthConstant
  rw [div_pow, ← Real.rpow_mul_natCast ht.le,
    show d₅ p m = p-(p-m)*(↑(5:ℕ):ℝ) by unfold d₅; push_cast; ring, Real.rpow_sub ht]
  ring

theorem delta_bound {T p m : ℝ} (ht : 1 ≤ T) (lo : 0.6255 ≤ p)
    (hi : p ≤ 9/14) (hm : m ≤ 1/2) :
    delta T p m ≤ deltaConstant*T^(d₆ p) := by
  have ht' : 0 < T := by linarith
  have h₁ : 1 ≤ T^(d₆ p) := Real.one_le_rpow ht (by unfold d₆ ξ; linarith)
  have h₂ := (sixth_bounds ht lo hm).2.2
  have he : (2*T^(ξ p-m))^6 * D' T p m = 2^6 * 2 * 100^6 * T^(d₆ p) := by
    unfold D'
    rw [mul_pow, div_pow, ← Real.rpow_mul_natCast ht'.le, ← Real.rpow_mul_natCast ht'.le,
      show d₆ p = (ξ p-m)*(↑(6:ℕ):ℝ) + p - (p-m)*(↑(6:ℕ):ℝ) by unfold d₆; push_cast; ring,
      Real.rpow_sub ht', Real.rpow_add ht']
    ring
  unfold delta deltaConstant
  rw [add_mul, one_mul, ← he]
  exact add_le_add h₁ (mul_le_mul_of_nonneg_right (pow_le_pow_left₀
    (Nat.cast_nonneg _) h₂ 6) (by unfold D'; positivity))

theorem lower_width {T p m : ℝ} (ht : 1 ≤ T) (lo : 0.639 ≤ p) (hi : p ≤ 9/14)
    (ml : 0.4946 ≤ m) (hm : m ≤ 1/2) :
    (fifthConstant / deltaConstant^(4/15:ℝ)) *
      (sixthLength T p m : ℝ)^(-(12/5:ℝ)) * (delta T p m)^(4/15:ℝ) ≤ D T p m := by
  have ht' : 0 < T := by linarith
  have h₁ := (sixth_bounds ht (by linarith : 0.6255 ≤ p) hm).2.1
  have h₂ := delta_bound ht (by linarith) hi hm
  have hc : 0 < deltaConstant := by unfold deltaConstant; positivity
  have hf : 0 < fifthConstant := by unfold fifthConstant; positivity
  have hd : 0 < delta T p m := by unfold delta D'; positivity
  have hs := (sieve_range lo hi ml hm).2.2.2.1
  calc
    _ ≤ (fifthConstant / deltaConstant^(4/15:ℝ)) *
        (T^(ξ p - m))^(-(12/5:ℝ)) * (deltaConstant*T^(d₆ p))^(4/15:ℝ) := by
      apply mul_le_mul _ (Real.rpow_le_rpow hd.le h₂ (by norm_num)) (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (by positivity) h₁ (by norm_num)) (by positivity)
    _ = fifthConstant * T^((ξ p - m)*(-(12/5:ℝ)) + d₆ p*(4/15)) := by
      rw [Real.mul_rpow hc.le (by positivity), ← Real.rpow_mul ht'.le, ← Real.rpow_mul ht'.le,
        Real.rpow_add ht']
      field_simp
    _ ≤ _ := by
      rw [width_eq ht']
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ht (by linarith)) hf.le

end GaussCircle.Dual
