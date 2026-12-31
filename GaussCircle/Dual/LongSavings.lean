module

public import GaussCircle.Dual.LongLength
public import GaussCircle.Dual.HighTransfer

/-! The two spacing bounds for the coarse ordinate count at the longer shift length. -/
set_option maxHeartbeats 1000000
@[expose] public noncomputable section
namespace GaussCircle.Dual.Longer
open Pair

theorem savings {T p m r V : ℝ} {H : ℕ} (ht : 1 ≤ T) (lo : 0.6255 ≤ p)
    (hi : p ≤ 9/14) (mh : m ≤ 1/2) (hh : (H:ℝ) = T^(h p m)) (rp : 0 < r) (vp : 0 < V)
    (ru : r ≤ (2000*2^6)*width (T^p) (T^(p-m)) (longLength T p m) 6)
    (vu : V ≤ scale (T^p) (T^(p-m)) (width (T^p) (T^(p-m)) (longLength T p m) 5) r) :
    r^2*V^3 ≤ 10^18*(Z (T^p) (T^(p-m)) r*(T^(p-m)*r)) ∧
    r^2*V^2 ≤ 10^18*(H*r) := by
  -- Both exponent comparisons improve as p increases throughout the stated range.
  have _ := hi
  have tp : 0 < T := zero_lt_one.trans_le ht
  have w (n : ℕ) : width (T^p) (T^(p-m)) (longLength T p m) n ≤
      T^(((n:ℝ)-1)*p-n*ξL p) := by
    have jl := (long_bounds ht lo mh).2.1
    rw [show ((n:ℝ)-1)*p-n*ξL p = (p-m)*n-(p+(ξL p-m)*n) by ring,
      Real.rpow_sub tp ((p-m)*n), Real.rpow_add tp p,
      Real.rpow_mul_natCast tp.le, Real.rpow_mul_natCast tp.le]
    unfold width
    gcongr
  have rb : r ≤ 128000*T^(5*p-6*ξL p) := by
    have w6 := w 6
    norm_num at w6 ru
    exact ru.trans (mul_le_mul_of_nonneg_left w6 (by norm_num))
  have vb : V ≤ 128000*T^(7*p+3*m-11*ξL p) := by
    have w5 := w 5
    norm_num at w5
    apply vu.trans
    unfold scale
    calc
      _ ≤ T^p*T^(4*p-5*ξL p)*(128000*T^(5*p-6*ξL p))/(T^(p-m))^3 := by gcongr
      _ = _ := by
        rw [mul_left_comm _ (128000:ℝ), mul_div_assoc, ← Real.rpow_mul_natCast tp.le,
          ← Real.rpow_add tp, ← Real.rpow_add tp, ← Real.rpow_sub tp]
        congr 2
        push_cast
        ring
  constructor
  · rw [show Z (T^p) (T^(p-m)) r*(T^(p-m)*r) = r^2*(T^p/(T^(p-m))^3) by
          unfold Z; field_simp, mul_left_comm (10^18:ℝ)]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg r)
    apply (pow_le_pow_left₀ vp.le vb 3).trans
    rw [mul_pow, ← Real.rpow_mul_natCast tp.le, ← Real.rpow_mul_natCast tp.le,
      ← Real.rpow_sub tp]
    refine mul_le_mul (by norm_num) (Real.rpow_le_rpow_of_exponent_le ht ?_)
      (by positivity) (by norm_num)
    push_cast
    unfold ξL
    linarith only [lo, mh]
  · rw [sq r, mul_assoc, mul_comm (H:ℝ) r, mul_left_comm (10^18:ℝ), hh]
    apply mul_le_mul_of_nonneg_left _ rp.le
    apply (mul_le_mul rb (pow_le_pow_left₀ vp.le vb 2) (sq_nonneg V) (by positivity)).trans
    rw [mul_pow, mul_mul_mul_comm, ← Real.rpow_mul_natCast tp.le, ← Real.rpow_add tp]
    refine mul_le_mul (by norm_num) (Real.rpow_le_rpow_of_exponent_le ht ?_)
      (by positivity) (by norm_num)
    push_cast
    unfold ξL h
    linarith only [lo, mh]

end GaussCircle.Dual.Longer
