module

public import GaussCircle.Dual.HighShape

/-! Exact phase, slope gap and amplitude in the coordinate h = X z⁹
around a stationary harmonic X. -/
set_option maxHeartbeats 1400000
@[expose] public noncomputable section
namespace GaussCircle.Dual.Pair.High
open Real Shape

structure Center (T : ℝ) (p : Row) (v : ℕ) (n : ℤ) (X s : ℝ) : Prop where
  xp : 0 < X
  sp : 0 < s
  vp : 0 < (v:ℝ)
  ratio : shiftRoot T p.2 p.1 / X^(1/9:ℝ) = s
  slope : (v:ℝ)*(1+s)^8 = (v:ℝ)+(n:ℝ)

variable {T : ℝ} {p : Row} {v : ℕ} {n : ℤ} {X s : ℝ}

private theorem scaled_root {z : ℝ} (hx : 0 < X) (hz : 0 < z) :
    (X*z^9)^(1/9:ℝ) = X^(1/9:ℝ)*z := by
  rw [Real.mul_rpow hx.le (by positivity), ← Real.rpow_natCast_mul hz.le]
  norm_num

theorem Center.phase (g : Center T p v n X s) {z : ℝ} (hz : 0 < z) :
    rowPhase T p v (X*z^9) - (n:ℝ)*(X*z^9) =
      rowPhase T p v X - (n:ℝ)*X - ((v:ℝ)*X*s)*(Shape.w s z)^2 := by
  have root : shiftRoot T p.2 p.1 = X^(1/9:ℝ)*s := by
    rw [mul_comm, ← div_eq_iff (Real.rpow_pos_of_pos g.xp _).ne']
    exact g.ratio
  have translated (y : ℝ) :
      (X^(1/9:ℝ)*y + shiftRoot T p.2 p.1)^9 = X*(y+s)^9 := by
    rw [root, ← mul_add, mul_pow, ← Real.rpow_mul_natCast g.xp.le]
    norm_num
  have at_center := translated 1
  rw [mul_one] at at_center
  unfold rowPhase predictedShift
  rw [scaled_root g.xp hz, translated, at_center, Shape.w, mul_pow (z-1),
    Real.sq_sqrt (shape_pos g.sp.le hz).le]
  linear_combination X*(z^9-1)*g.slope - (v:ℝ)*X*phase_factor s z

theorem Center.gap (g : Center T p v n X s) {z : ℝ} (hz : 0 < z) :
    ((n:ℝ) - rowSlope T p v (X*z^9))*(9*z^8) = 2*(v:ℝ)*s*Shape.w s z*d s z := by
  have power : (1+s/z)^8*z^8 = (z+s)^8 := by
    rw [← mul_pow, add_mul, one_mul, div_mul_cancel₀ _ hz.ne']
  have hp := Real.sqrt_pos.mpr (shape_pos g.sp.le hz)
  rw [rowSlope, harmonicSlope, scaled_root g.xp hz, ← div_div, g.ratio,
    Shape.w, d, mul_assoc (2*(v:ℝ)*s), mul_assoc (z-1), mul_div_cancel₀ _ hp.ne']
  linear_combination -(9*z^8)*g.slope + (v:ℝ)*slope_factor s z - (9*(v:ℝ))*power

theorem Center.amplitude (g : Center T p v n X s) :
    X*M s*(√(2*((v:ℝ)*X*s)))⁻¹ = (√((v:ℝ)*curvature T p.2 p.1 X))⁻¹ := by
  have := g.xp
  have := g.sp
  have := g.vp
  rw [M, at_one, curvature, g.ratio]
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, mul_pow, div_pow, inv_pow, inv_pow,
    Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  field_simp
  norm_num

end GaussCircle.Dual.Pair.High
