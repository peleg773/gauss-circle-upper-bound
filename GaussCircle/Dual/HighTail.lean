module

public import GaussCircle.Dual.HighInterior
public import GaussCircle.Dual.HighFresnel

/-! Convert the two Fresnel tails back to distances from endpoint slopes.
The smooth correction is charged to the lower endpoint of the harmonic
interval. -/
set_option maxHeartbeats 1600000
@[expose] public noncomputable section
namespace GaussCircle.Dual.Pair.High.Interior
open Real

variable {T X s a b B : ℝ} {H v : ℕ} {p : Row} {n : ℤ}

private theorem tail {D V u z y : ℝ} (dp : 0 < D) (vp : 0 < V) (up : 0 < u)
    (zl : 1/2 ≤ z) (yb : y ≤ B) (eq : D*(9*z^8) = 2*V*u*y) :
    1/V*(1/u) ≤ 100*B*(1/D) := by
  have l := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) zl 8
  have h := mul_le_mul_of_nonneg_left yb (by positivity : 0 ≤ 2*V*u)
  have m : D ≤ 100*B*(V*u) := by
    linarith only [mul_le_mul_of_nonneg_left l dp.le,eq,h,dp]
  rw [← mul_div_mul_comm,one_mul,mul_one_div]
  exact (div_le_div_iff₀ (by positivity) dp).mpr (by linarith only [m])

private theorem price {D E V l u : ℝ} (xp : 0 < X) (bp : 0 < B)
    (dp : 0 < D) (ep : 0 < E) (vp : 0 < V)
    (bound : D ≤ 10^9*V) (left : 1/V*(1/l) ≤ 100*B*(1/D))
    (right : 1/V*(1/u) ≤ 100*B*(1/E)) :
    X*(4*B/(X*V) + B*(3/(X*V)*(1/l + 1/u))) ≤
      (4*10^9*B+300*B^2)*(1/D+1/E) := by
  have lb : 1/V ≤ 10^9*(1/D) := by
    rw [mul_one_div,div_le_div_iff₀ vp dp]
    linarith only [bound]
  calc
    _ = 4*B*(1/V) + 3*B*(1/V*(1/l)+1/V*(1/u)) := by
      rw [mul_add,← mul_div_assoc,mul_div_mul_left _ _ xp.ne']
      field_simp
    _ ≤ 4*B*(10^9*(1/D+1/E)) + 3*B*(100*B*(1/D)+100*B*(1/E)) := by
      refine add_le_add (mul_le_mul_of_nonneg_left (lb.trans ?_) (by positivity))
        (mul_le_mul_of_nonneg_left (add_le_add left right) (by positivity))
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)
    _ = _ := by ring

theorem estimate (g : Interior T H p v n X s a b) (ctrl : Shape.Control s B) (W : ℝ) :
    X*‖Shape.model s (v*X*s) a b - Shape.main s (v*X*s)‖ ≤
      (4*10^9*B+300*B^2)*cost T H p v W n := by
  let V := (v:ℝ)*s
  let D := rowSlope T p v H - n
  let E := (n:ℝ) - rowSlope T p v (2*H)
  have dp : 0 < D := zero_lt_one.trans g.window.1
  have ep : 0 < E := zero_lt_one.trans g.window.2
  have vp : 0 < V := mul_pos g.vp g.sp
  have xp := g.xp
  have eq : cost T H p v W n = 1/D+1/E := by
    have l : 1 < |rowSlope T p v H - n| := by rw [abs_of_pos dp]; exact g.window.1
    have u : 1 < |rowSlope T p v (2*H) - n| := by
      rw [abs_sub_comm,abs_of_pos ep]; exact g.window.2
    rw [cost,endpoint,endpoint,ite_eq_right (not_le.mpr l),ite_eq_right (not_le.mpr u),
      abs_of_pos dp,abs_sub_comm,abs_of_pos ep]
  have le := g.toCenter.gap (by linarith only [g.ha] : 0 < a)
  have ue := g.toCenter.gap (by linarith only [g.bl] : 0 < b)
  rw [g.left] at le
  rw [g.right] at ue
  have lh := tail dp vp (neg_pos.mpr (Shape.w_neg g.sp g.ha g.al)) g.ha
    (ctrl.bounds a ⟨g.ha,by linarith only [g.al]⟩).2.2 (by unfold D V; linear_combination -le)
  have bl : 1/2 ≤ b := by linarith only [g.bl]
  have uh := tail ep vp (Shape.w_pos g.sp g.bl) bl (ctrl.bounds b ⟨bl,g.hb⟩).2.2
    (by unfold E V; linear_combination ue)
  rw [eq,show (v:ℝ)*X*s = X*V by unfold V; ring]
  exact (mul_le_mul_of_nonneg_left (ctrl.estimate (by positivity) g.ha g.al g.bl g.hb)
    xp.le).trans (price xp (zero_lt_one.trans_le ctrl.bp) dp ep vp g.bound lh uh)

end GaussCircle.Dual.Pair.High.Interior
