module

public import GaussCircle.SampleOrder
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! Physical moment factors in §§7.5–7.6. The piece of H is selected
at the actual value of log Y / (6 log W), after all rounding. -/
set_option maxHeartbeats 1400000
@[expose] public noncomputable section
namespace GaussCircle.Sampling
open Real

def Order.factor : Order → ℝ → ℝ → ℝ
  | .twelve, W, Y => (1+W^2/Y^(1/3:ℝ))^(1/4:ℝ)
  | .eight, W, Y => (1+W^2/Y^(1/2:ℝ))^(1/4:ℝ) * (1+W^2/Y^(9/16:ℝ))^(1/8:ℝ)
  | .ten, W, Y => W^(momentLoss (log Y/(6*log W))/10)

def Order.valid : Order → ℝ → ℝ → Prop
  | .twelve, W, Y => W^4 ≤ Y
  | .eight, W, Y => W^(10/3:ℝ) ≤ Y ∧ Y ≤ W^(51/10:ℝ)
  | .ten, W, Y => 0.434 ≤ log Y/(6*log W) ∧ log Y/(6*log W) ≤ 0.62

variable {a b T : ℝ}

theorem log_ratio (ht : 1 < T) (a b : ℝ) :
    log (T^b)/(6*log (T^a)) = b/(6*a) := by
  have hp := zero_lt_one.trans ht
  have hl := log_pos ht
  rw [Real.log_rpow hp,Real.log_rpow hp]
  by_cases ha : a = 0
  · simp [ha]
  field_simp

private theorem factor_term (ht : 1 < T) (a b d : ℝ)
    {q : ℝ} (hq : 0 ≤ q) (hu : q ≤ 1) :
    (1+(T^a)^2/(T^b)^d)^q ≤ 2*T^(max (2*a-b*d) 0*q) := by
  have hp := zero_lt_one.trans ht
  have h₁ := Real.one_le_rpow ht.le (le_max_right (2*a-b*d) 0)
  have h₂ := Real.rpow_le_rpow_of_exponent_le ht.le (le_max_left (2*a-b*d) 0)
  rw [← Real.rpow_mul_natCast hp.le,← Real.rpow_mul hp.le,← Real.rpow_sub hp]
  push_cast
  have hs : 1+T^(a*2-b*d) ≤ 2*T^max (2*a-b*d) 0 := by rw [mul_comm a]; linarith
  apply (Real.rpow_le_rpow (by positivity) hs hq).trans
  rw [Real.mul_rpow (by norm_num) (by positivity),← Real.rpow_mul hp.le]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le (by norm_num) hu) (by positivity)

theorem factor_bound (ht : 1 < T) (ha : 0 < a) (b : ℝ) (o : Order) :
    o.factor (T^a) (T^b) ≤ 4*T^(o.power a b) := by
  have hp := zero_lt_one.trans ht
  cases o with
  | twelve =>
    rw [Order.factor,Order.power]
    apply (factor_term ht a b (1/3) (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)).trans
    rw [show b*(1/3) = b/3 by ring,show ∀ x : ℝ, x*(1/4) = x/4 from fun x => by ring]
    gcongr
    norm_num
  | eight =>
    rw [Order.factor,Order.power]
    apply (mul_le_mul
      (factor_term ht a b (1/2) (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num))
      (factor_term ht a b (9/16) (by norm_num : (0:ℝ) ≤ 1/8) (by norm_num))
      (by positivity) (by positivity)).trans_eq
    rw [show b*(1/2) = b/2 by ring,show b*(9/16) = 9*b/16 by ring,
      mul_mul_mul_comm,← Real.rpow_add hp]
    ring_nf
  | ten =>
    rw [Order.factor,log_ratio ht,← Real.rpow_mul hp.le]
    apply le_trans _ (le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 4))
    apply Real.rpow_le_rpow_of_exponent_le ht.le
    have h : a*(b/(6*a)) = b/6 := by field_simp
    simp only [momentLoss,Order.power,max_def]
    split_ifs <;> linarith

theorem power_change (o : Order) {x y d : ℝ} (hd : 0 < d)
    (ha : a ≤ x+2*d) (hb : y-5*d ≤ b) :
    o.power a b ≤ o.power x y + 10*d := by
  cases o <;> simp only [Order.power,max_def] <;> split_ifs <;> linarith

end GaussCircle.Sampling
