module

public import GaussCircle.Dual.HighShape
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! A regular quadratic coordinate and its correction factor. In the
formula for c, both divided differences have already been evaluated
as polynomials. Consequently z = 1 needs no singular integral. -/
set_option maxHeartbeats 2000000
@[expose] public noncomputable section
namespace GaussCircle.Dual.Pair.High.Shape
open Real

variable {s z : ℝ}

theorem w_sq (hs : 0 < s) (hz : 0 < z) :
    s*w s z^2 = (1+s)^8*(z^9-1) - ((z+s)^9-(1+s)^9) := by
  rw [phase_factor,w,mul_pow,sq_sqrt (shape_pos hs.le hz).le,mul_assoc]

theorem wd (hs : 0 < s) (hz : 0 < z) :
    w s z*d s z = (z-1)*weight s z := by
  have h := sqrt_pos.mpr (shape_pos hs.le hz)
  rw [w,d]
  field_simp

theorem w_jet (hs : 0 < s) (hz : 0 < z) : HasDerivAt (w s) (d s z) z := by
  have dp : DifferentiableAt ℝ (shape s) z := by
    unfold shape
    fun_prop
  have p := shape_pos hs.le hz
  have h := ((hasDerivAt_id' z).sub_const 1).mul (dp.hasDerivAt.sqrt p.ne')
  let l := 1*√(shape s z)+(z-1)*(deriv (shape s) z/(2*√(shape s z)))
  have dw : HasDerivAt (w s) l z := h
  suffices q : l = d s z by rw [← q]; exact dw
  by_cases he : z = 1
  · subst z
    have e : weight s 1 = shape s 1 := (sub_eq_zero.mp (by simpa only [one_pow,one_mul,sub_self,zero_mul] using weight_gap s 1)).symm
    unfold l d
    rw [e,sub_self,zero_mul,add_zero,one_mul,eq_div_iff (sqrt_pos.mpr p).ne',← sq,sq_sqrt p.le]
  have deriv := ((((hasDerivAt_pow 9 z).sub_const 1).const_mul ((1+s)^8)).sub
    ((((hasDerivAt_id' z).add_const s).pow 9).sub_const ((1+s)^9)))
  have dd := ((dw.pow 2).const_mul s).congr_of_eventuallyEq
    (f₁:=fun t : ℝ => (1+s)^8*(t^9-1)-((t+s)^9-(1+s)^9))
    ((eventually_gt_nhds hz).mono (fun _ hpos => (w_sq hs hpos).symm))
  have eq := dd.unique deriv
  have wn : w s z ≠ 0 := mul_ne_zero (sub_ne_zero.mpr he) (sqrt_pos.mpr p).ne'
  apply mul_left_cancel₀ (mul_ne_zero hs.ne' wn)
  norm_num at eq
  linear_combination eq/2 + (slope_factor s z)/2 - s*(wd hs hz)

theorem amplitude_identity (hs : 0 < s) (hz : 0 < z) :
    9*z^8 - M s*d s z = c s z*w s z*d s z := by
  have p := shape_pos hs.le hz
  have p₀ := shape_pos hs.le zero_lt_one
  have a := weight_pos hs.le hz
  have div : √(shape s z) - √(shape s 1) =
      (z-1)*shapeGap s z/(√(shape s z)+√(shape s 1)) := by
    rw [eq_div_iff (by positivity),mul_comm,← sq_sub_sq,Real.sq_sqrt p.le,Real.sq_sqrt p₀.le,shape_gap]
  rw [mul_assoc (c s z),wd hs hz,c,M,d]
  have e : z^8*√(shape s z) - weight s z/√(shape s 1) =
      (z-1)*(z^8*shapeGap s z/(√(shape s z)+√(shape s 1))+weightGap s z/√(shape s 1)) := by
    rw [mul_add,← mul_div_assoc,← mul_div_assoc,mul_left_comm (z-1),div_eq_mul_inv ((z:ℝ)^8*_),
      mul_assoc (z^8),← div_eq_mul_inv,← div,← weight_gap]
    field_simp
    linear_combination z^8*(Real.sq_sqrt p₀.le)
  rw [show 9*z^8 - 9/√(shape s 1)*(weight s z/√(shape s z)) =
    9/√(shape s z)*(z^8*√(shape s z)-weight s z/√(shape s 1)) by field_simp,e]
  field_simp

end GaussCircle.Dual.Pair.High.Shape
