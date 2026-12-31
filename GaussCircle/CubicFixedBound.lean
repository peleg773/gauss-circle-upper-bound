module

public import GaussCircle.CubicFixedScale
public import GaussCircle.CubicSievePrefix

/-! Combining the fixed moment with the arithmetic pair count in (45).
All logarithmic losses in this step fit below the target exponent. -/
set_option maxHeartbeats 1000000
@[expose] public noncomputable section
namespace GaussCircle.Cubic.Fixed
open Real

def price := spacingConstant 1 * 6001

theorem price_ge : 1 ≤ price := by
  unfold price
  linarith [spacingConstant_ge (C := 1) le_rfl]

variable {T p m K : ℝ} {H : ℕ}

theorem pair_bound (ht : 1 ≤ T) (lo : 9/14 ≤ p) (hi : p ≤ 29/42)
    (ml : 1/2 - 9*p/56 ≤ m) (mh : m ≤ m₀ p) :
    pairRatio T p m ≤ price*T^(-saving p m) := by
  have tp := zero_lt_one.trans_le ht
  have sp := spacingConstant_ge (C := 1) le_rfl
  have hl : 1 + log T ≤ 6001*T^(1/6000:ℝ) := by
    have h := log_le_sub_one_of_pos (show 0 < T^(1/6000:ℝ) by positivity)
    rw [Real.log_rpow tp] at h
    linarith [Real.one_le_rpow ht (by norm_num : (0:ℝ) ≤ 1/6000)]
  apply (spacing_all ht lo hi ml mh (C := 1) le_rfl
    (by positivity : 0 ≤ 1/(J T p m)^2) le_rfl
    (by rw [mul_one] : 2/(J T p m)^3 ≤ 2*1/(J T p m)^3)).trans
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl (zero_le_one.trans sp))
    (by positivity : 0 ≤ T^(-(47*p/28-2*m)))).trans_eq ?_
  rw [price,show -saving p m = 1/6000 + (-(47*p/28-2*m)) by unfold saving; ring,
    Real.rpow_add tp]
  ring

theorem gain (ht : 1 ≤ T) (lo : 9/14 ≤ p) (hi : p ≤ 29/42)
    (ml : 1/2 - 9*p/56 ≤ m) (mh : m ≤ m₀ p) (hk : 1 ≤ K) :
    ((K*T^(cost p m))*pairRatio T p m)^(1/q) ≤ (K*price)*T^(θ-p/2) := by
  have tp := zero_lt_one.trans_le ht
  have kp := zero_lt_one.trans_le hk
  have k1 := one_le_mul_of_one_le_of_one_le hk price_ge
  have qp : 0 < q := by norm_num [q]
  have nn := pairRatio_nonneg T p m
  have h : K*T^(cost p m)*pairRatio T p m ≤ K*price*T^((θ-p/2)*q) := by
    refine (mul_le_mul_of_nonneg_left (pair_bound ht lo hi ml mh)
      (by positivity : 0 ≤ K*T^(cost p m))).trans ?_
    rw [mul_mul_mul_comm,← Real.rpow_add tp,← sub_eq_add_neg]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ht (margin lo hi mh))
      (zero_le_one.trans k1)
  apply (Real.rpow_le_rpow (by positivity) h (by positivity : 0 ≤ 1/q)).trans
  rw [Real.mul_rpow (zero_le_one.trans k1) (by positivity),← Real.rpow_mul tp.le,
    mul_assoc,mul_one_div_cancel qp.ne',mul_one]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le k1 (by norm_num [q])) (by positivity)

def total (K : ℝ) := 2 + variation*10*(K*price)

theorem total_pos (hk : 1 ≤ K) : 0 < total K := by
  have := zero_lt_one.trans_le price_ge
  have := zero_lt_one.trans_le hk
  unfold total variation
  positivity

theorem scale_rows (ht : 1 ≤ T) (lo : 9/14 ≤ p) (hi : p ≤ 29/42)
    (ml : 1/2 - 9*p/56 ≤ m) (mh : m ≤ m₀ p) (hh : (H:ℝ) = T^(h p m)) (hk : 1 ≤ K) :
    T^(m-h p m-p/2) *
      (2*H*J T p m + variation*10*(H*T^(p-m)) *
        ((K*T^(cost p m))*pairRatio T p m)^(1/q)) ≤ total K * T^θ := by
  have tp := zero_lt_one.trans_le ht
  have hv : 0 < variation := by unfold variation; positivity
  have hJ : J T p m ≤ T^(x p m) := (Dual.cubic_bounds ht lo mh).2.2
  let e := m-h p m-p/2
  have hend : T^e * (2*H*J T p m) ≤ 2*T^θ := by
    calc
      _ ≤ T^e * (2*H*T^(x p m)) := by gcongr
      _ = 2*T^(p/4) := by
        rw [hh,show p/4 = e + (h p m + x p m) by unfold e x; ring,
          Real.rpow_add tp e,Real.rpow_add tp (h p m)]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le ht (by unfold θ; linarith)) (by norm_num)
  have eq : T^e * (H*T^(p-m)) * T^(θ-p/2) = T^θ := by
    rw [hh, ← Real.rpow_add tp, ← Real.rpow_add tp, ← Real.rpow_add tp]
    congr 1
    unfold e
    ring
  rw [mul_add,total,add_mul]
  refine add_le_add hend ?_
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (gain ht lo hi ml mh hk) (by positivity : 0 ≤ variation*10*(H*T^(p-m))))
    (by positivity : 0 ≤ T^e)).trans_eq
  rw [← eq]
  ring

end GaussCircle.Cubic.Fixed
