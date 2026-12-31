module

public import GaussCircle.CubicPlain
public import GaussCircle.CubicSieveScales

/-! Cost of a fixed cubic moment. The price of covering the third
interval is max(0, σx − λ). The excess in the assumed moment is x/30. -/
set_option maxHeartbeats 900000
@[expose] public noncomputable section
namespace GaussCircle.Cubic.Fixed
open Smoothing MeasureTheory

def cost (p m : ℝ) := max (x p m * σ - lam p m) 0 + x p m * (1/30)
def saving (p m : ℝ) := 47*p/28 - 2*m - 1/6000

variable {p m T K : ℝ} {J : ℕ}

/-- Both branches have room to absorb the logarithm in the pair count.
The statement also covers the extended small-m range. -/
theorem margin (lo : 9/14 ≤ p) (hi : p ≤ 29/42) (mh : m ≤ m₀ p) :
    cost p m - saving p m ≤ (θ-p/2)*q := by
  unfold m₀ θ at mh
  unfold cost saving x σ lam θ q
  rw [max_def]
  split <;> linarith

private theorem cover_size (ht : 1 ≤ T) (hj : (J:ℝ) ≤ T^(x p m)) :
    2*(radiusConstant*T^(-lam p m))*(J:ℝ)^σ+1 ≤
      (2*radiusConstant+1)*T^max (x p m*σ-lam p m) 0 := by
  have tp := zero_lt_one.trans_le ht
  have hr : 0 < radiusConstant := by norm_num [radiusConstant]
  rw [add_mul, one_mul, ← mul_assoc 2 radiusConstant, mul_assoc]
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity)) (Real.one_le_rpow ht (le_max_right ..))
  apply (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg J) hj
    (by norm_num [σ] : 0 ≤ σ)) (by positivity : 0 ≤ T^(-lam p m))).trans
  rw [← Real.rpow_mul tp.le, ← Real.rpow_add tp, neg_add_eq_sub]
  exact Real.rpow_le_rpow_of_exponent_le ht (le_max_left ..)

theorem scale (ht : 1 ≤ T) (hj : 0 < J) (jle : (J:ℝ) ≤ T^(x p m))
    (hk : 1 ≤ K) {b : Fin J → ℂ}
    (h : ∀ z : Point, (∫ y in tile J z, ‖weyl J b y‖^q) ≤ K*(J:ℝ)^(10/3:ℝ)) :
    (∫ y in window (radiusConstant*T^(-lam p m)), ‖weyl J b y‖^q) ≤
      boxVol J * (loss K*T^(cost p m)) * (J:ℝ)^q := by
  have tp := zero_lt_one.trans_le ht
  have jp : 0 < (J:ℝ) := by positivity
  have kp := zero_lt_one.trans_le hk
  have rp : 0 < radiusConstant := by norm_num [radiusConstant]
  have qp : 0 < q := by norm_num [q]
  have tileBound := window_of_tiles (τ := σ) (b := b) hj
    (by positivity : 0 < radiusConstant*T^(-lam p m)) qp (by positivity) h
  apply tileBound.trans
  have exp : (J:ℝ)^(10/3:ℝ) ≤ (J:ℝ)^q/(J:ℝ)^6*T^(x p m*(1/30)) := by
    rw [show (10/3:ℝ) = q-6+1/30 by norm_num [q], Real.rpow_add jp,
      Real.rpow_sub jp, Real.rpow_ofNat, Real.rpow_mul tp.le]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow jp.le jle (by norm_num)) (by positivity)
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (cover_size ht jle) (by norm_num : (0:ℝ) ≤ 4))
    (mul_le_mul_of_nonneg_left exp kp.le) (by positivity) (by positivity)).trans_eq ?_
  rw [cost,Real.rpow_add tp]
  unfold boxVol loss
  field_simp

end GaussCircle.Cubic.Fixed
