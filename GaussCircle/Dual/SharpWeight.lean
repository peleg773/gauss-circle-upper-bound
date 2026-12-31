module

public import GaussCircle.SmallHSaddle
public import GaussCircle.Dual.Poisson.Reciprocal

@[expose] public noncomputable section
namespace GaussCircle.Dual.Sharp

open SmallH Poisson Finset VanDerCorput

/-- The reciprocal saddle contributes the same unit complex factor at every frequency. -/
theorem main_norm {T X : ℝ} (b : Block T) (c : ℝ) (hp : 0 < X) :
    ‖∑ q ∈ frequencies b X c, e (-(c/4)*q) * reciprocalSaddleTerm (X/4) q‖ = ‖dualSum b X c‖ := by
  let u : ℂ := (1 + Complex.I) / (Real.sqrt 2 : ℂ)
  have hu : ‖u‖ = 1 := by
    unfold u
    rw [norm_div, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Complex.norm_def]
    norm_num [Complex.normSq_apply]
  have hfour : (4 : ℝ)^(1/4 : ℝ) = Real.sqrt 2 := by
    calc
      _ = ((2 : ℝ)^(2 : ℝ))^(1/4 : ℝ) := by norm_num
      _ = _ := by rw [← Real.rpow_mul (by norm_num), Real.sqrt_eq_rpow]; norm_num
  calc
    _ = ‖u * dualSum b X c‖ := by
      classical
      rw [dualSum, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl ?_
      intro q hq
      have hq' : 1 ≤ q := (mem_Icc.mp (mem_filter.mp hq).1).1
      have hqr : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
      have hs : 2 * Real.sqrt (X/4 * q) = Real.sqrt (X*q) := by
        rw [div_mul_eq_mul_div, Real.sqrt_div (by positivity),
          show Real.sqrt 4 = 2 from (Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)).mpr
            (by norm_num)]
        ring
      rw [reciprocalSaddleTerm, hs, Real.div_rpow hp.le (by norm_num), hfour,
        Real.rpow_neg hqr.le, saddleWeight,
        show Real.sqrt (X*q) - c/4*q = -(c/4)*q + Real.sqrt (X*q) by ring, e_add]
      unfold u
      push_cast
      ring
    _ = _ := by rw [norm_mul, hu, one_mul]

theorem scale {T X y : ℝ} (b : Block T) (ht : 4 ≤ T) (hx : b.H*T ≤ X) (hy : 0 < y)
    (hu : y ≤ 9*b.M/4) :
    Real.sqrt (y^3/(X/4)) ≤ 8*T^(b.m-b.p/2) := by
  have ht' : 0 < T := by linarith
  have hp : 0 < X := (mul_pos (show 0 < b.H by linarith [b.Hge]) ht').trans_le hx
  have hid : (T^(b.m-b.p/2))^2 * (b.H*T) = b.M^3 := by
    rw [SmallH.HT_eq b ht, SmallH.M_eq b ht, ← Real.rpow_mul_natCast ht'.le,
      ← Real.rpow_mul_natCast ht'.le, ← Real.rpow_add ht']
    congr 1
    push_cast
    ring
  refine Real.sqrt_le_iff.mpr ⟨by positivity, (div_le_iff₀ (by positivity)).mpr ?_⟩
  calc
    y^3 ≤ (9*b.M/4)^3 := pow_le_pow_left₀ hy.le hu _
    _ ≤ (8*T^(b.m-b.p/2))^2 * (b.H*T/4) := by
      rw [mul_pow, ← mul_div_assoc, mul_assoc, hid]
      linarith only [pow_pos b.Mpos 3]
    _ ≤ _ := by gcongr

end GaussCircle.Dual.Sharp
