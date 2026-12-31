module

public import GaussCircle.Dual.WangTransfer
public import GaussCircle.Dual.ProjectionTransfer

/-! Alternative shift length for the two middle sieves. The first term
of the two-interval estimate is independent of the adjustment. The other
powers, including the Wang terms, fit with an extra 9/5000 in ξ. -/
set_option maxHeartbeats 1200000
@[expose] public noncomputable section
namespace GaussCircle.Dual.Longer

def ξL (p : ℝ) := (11*p+1)/15 + 9/5000
def d₆L (p : ℝ) := 6*ξL p - 5*p

def wangExponent (p m : ℝ) : ℝ :=
  max (max ((1 + 4*p + 5*m + 6*ξL p)/30) ((1 + 3*p + 6*ξL p)/20)) (ξL p - p/2)

def sieveExponent (p m : ℝ) : ℝ :=
  max (max ((1 + 9*p + 5*m)/30) ((1 + 9*p + 5*d₆L p/6)/22))
    (max ((1 + 10*p + 11*m)/42) (ξL p - p/2))

theorem wang_le {p m : ℝ} (hp : p ≤ 9/14) (hm : m ≤ 1/2)
    (hor : m ≤ 0.4946 ∨ p ≤ 0.639) : wangExponent p m ≤ θ := by
  unfold wangExponent θ ξL
  rw [max_le_iff, max_le_iff]
  rcases hor with h | h <;> constructor <;> try constructor
  all_goals linarith

/-- Hypotheses for the power comparisons in the application of Lemma 6.
Here j = log_T J and d₆L denotes the exponent of Δ. -/
def LongRange (p m : ℝ) : Prop :=
  let j := ξL p - m
  0 < d₆L p ∧ d₆L p < j ∧ d₅ p m < 0 ∧
    0 < d₅ p m + 12*j/5 - 4*d₆L p/15 ∧ 0 < j + d₅ p m/4 - d₆L p/6

theorem long_range {p m : ℝ} (lo : 0.639 ≤ p) (hi : p ≤ 9/14)
    (ml : 0.4946 ≤ m) (mh : m ≤ 1/2) : LongRange p m := by
  unfold LongRange d₅ d₆L ξL
  dsimp only
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

theorem sieve_le {p m : ℝ} (hp : p ≤ 9/14) (hm : m ≤ 1/2) : sieveExponent p m ≤ θ := by
  unfold sieveExponent d₆L ξL θ
  simp only [max_le_iff]
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

def longLength (T p m : ℝ) := ⌈T^(ξL p - m)⌉₊

theorem long_bounds {T p m : ℝ} (ht : 1 ≤ T) (hp : 0.6255 ≤ p) (hm : m ≤ 1/2) :
    1 ≤ longLength T p m ∧ T^(ξL p-m) ≤ longLength T p m ∧
      (longLength T p m : ℝ) ≤ 2*T^(ξL p-m) := by
  have h : 1 ≤ T^(ξL p-m) := Real.one_le_rpow ht (by unfold ξL; linarith)
  have h₁ := Nat.le_ceil (T^(ξL p-m))
  exact ⟨by exact_mod_cast h.trans h₁, h₁, by
    unfold longLength
    linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ T^(ξL p-m))]⟩

theorem long_scale {T p m : ℝ} {H : ℕ} (ht : 1 ≤ T) (hp : 0.6255 ≤ p) (hm : m ≤ 1/2)
    (R : Rectangle T (T^p) (T^(p-m)) H)
    {s : ℕ × ℕ} (hs : s ∈ sites H (band (T^(p-m)))) :
    amplitude T s * ((longLength T p m:ℝ)/s.2)^7 ≤ 2*(100^7*2^7) := by
  apply R.variation_scale hs
  apply scaled_power ht (long_bounds ht hp hm).2.2 (by norm_num)
  unfold ξL
  push_cast
  linarith

def longDelta (T p m : ℝ) := 1 + (longLength T p m : ℝ)^6 * D' T p m

theorem long_delta_bound {T p m : ℝ} (ht : 1 ≤ T) (lo : 0.6255 ≤ p)
    (hi : p ≤ 9/14) (hm : m ≤ 1/2) :
    longDelta T p m ≤ deltaConstant*T^(d₆L p) := by
  have ht' : 0 < T := by linarith
  have h₁ : 1 ≤ T^(d₆L p) := Real.one_le_rpow ht (by unfold d₆L ξL; linarith)
  have h₂ := (long_bounds ht lo hm).2.2
  have he : (2*T^(ξL p-m))^6 * D' T p m = 2^6 * 2 * 100^6 * T^(d₆L p) := by
    unfold D'
    rw [mul_pow, div_pow, ← Real.rpow_mul_natCast ht'.le, ← Real.rpow_mul_natCast ht'.le,
      show d₆L p = (ξL p-m)*(↑(6:ℕ):ℝ) + p - (p-m)*(↑(6:ℕ):ℝ) by unfold d₆L; push_cast; ring,
      Real.rpow_sub ht', Real.rpow_add ht']
    ring
  unfold longDelta deltaConstant
  rw [add_mul, one_mul, ← he]
  exact add_le_add h₁ (mul_le_mul_of_nonneg_right (pow_le_pow_left₀
    (Nat.cast_nonneg _) h₂ 6) (by unfold D'; positivity))

theorem long_width {T p m : ℝ} (ht : 1 ≤ T) (lo : 0.639 ≤ p) (hi : p ≤ 9/14)
    (ml : 0.4946 ≤ m) (hm : m ≤ 1/2) :
    (fifthConstant / deltaConstant^(4/15:ℝ)) *
      (longLength T p m : ℝ)^(-(12/5:ℝ)) * (longDelta T p m)^(4/15:ℝ) ≤ D T p m := by
  have ht' : 0 < T := by linarith
  have h₁ := (long_bounds ht (by linarith : 0.6255 ≤ p) hm).2.1
  have h₂ := long_delta_bound ht (by linarith) hi hm
  have hc : 0 < deltaConstant := by unfold deltaConstant; positivity
  have hf : 0 < fifthConstant := by unfold fifthConstant; positivity
  have hd : 0 < longDelta T p m := by unfold longDelta D'; positivity
  have hs := (long_range lo hi ml hm).2.2.2.1
  calc
    _ ≤ (fifthConstant / deltaConstant^(4/15:ℝ)) *
        (T^(ξL p - m))^(-(12/5:ℝ)) * (deltaConstant*T^(d₆L p))^(4/15:ℝ) := by
      apply mul_le_mul _ (Real.rpow_le_rpow hd.le h₂ (by norm_num)) (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (by positivity) h₁ (by norm_num)) (by positivity)
    _ = fifthConstant * T^((ξL p - m)*(-(12/5:ℝ)) + d₆L p*(4/15)) := by
      rw [Real.mul_rpow hc.le (by positivity), ← Real.rpow_mul ht'.le, ← Real.rpow_mul ht'.le,
        Real.rpow_add ht']
      field_simp
    _ ≤ _ := by
      rw [width_eq ht']
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ht (by linarith)) hf.le

end GaussCircle.Dual.Longer
