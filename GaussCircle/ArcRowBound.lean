module

public import GaussCircle.ArcRowMain
public import GaussCircle.ArcRowTail
public import GaussCircle.ArcRowOuter

/-! The uniform single-frequency estimate in the third transform. -/
set_option maxHeartbeats 1800000
@[expose] public noncomputable section
namespace GaussCircle.Arc.Third
open Real Dual.Pair.High Quadratic

def price (B V : ℝ) := 256 + B*(32*(1+1/V)+9*B)
def cost (ℓ u v ω a b q : ℝ) := endpoint (width ℓ u a) (slope ℓ u v ω a - q) +
  endpoint (width ℓ u a) (slope ℓ u v ω b - q)

variable {ℓ u v ω a b q B : ℝ}
namespace Data
variable (g : Data ℓ u v ω a b)
include g

theorem cost_nn (q : ℝ) : 0 ≤ cost ℓ u v ω a b q := by
  have nn (x : ℝ) : 0 ≤ endpoint (width ℓ u a) x := by
    unfold endpoint
    split
    · exact zero_le_one.trans g.wp
    · positivity
  exact add_nonneg (nn _) (nn _)

theorem inside (α : ℝ) (ctrl : Controls B) (h : slope ℓ u v ω b ≤ q ∧ q ≤ slope ℓ u v ω a) :
    ‖mode ℓ α u v ω a b q - response ℓ α u v ω q‖ ≤
      price B (size ℓ u a)*cost ℓ u v ω a b q := by
  let d := q/ℓ-v
  let X := centerX u d ω
  let s := shapeS u d ω
  let V := size ℓ u a
  let W := width ℓ u a
  have vp : 0 < V := g.sp
  have bp := zero_lt_one.trans_le ctrl.1
  obtain ⟨dp,hx,eq,hs,hu,ho,_⟩ := g.stationary h
  have xp : 0 < X := g.pos.trans_le hx.1
  have dp' : 0 < ℓ*d := mul_pos g.lp dp
  have h3 := g.ba.trans (show 2*a ≤ 3*a by linarith only [g.pos])
  have lo : V/4 ≤ ℓ*d := by
    have he : ℓ*d = q - ℓ*v := by have := g.lp; unfold d; field_simp
    rw [he,← eq]
    exact (g.slope_bounds hx.1 (hx.2.trans h3)).1
  have hw : √(X/(ℓ*d)) ≤ 3*W := width_le vp xp (hx.2.trans g.ba) lo
  obtain ⟨ha,al,bl,hb,ea,eb⟩ := g.normalized hx
  let ca := endpoint W (slope ℓ u v ω a - q)
  let cb := endpoint W (slope ℓ u v ω b - q)
  have tail_bound {x t : ℝ} (hl : 1/2 ≤ x) (hr : x ≤ 2) (he : X*x^2 = t) :
      X*tail (ℓ*d*X) (Quadratic.w s x) ≤ 9*B*endpoint W (slope ℓ u v ω t - q) := by
    apply tail_le ctrl.1 xp dp' hw
    rw [← he,g.slope_gap]
    exact gap_le xp hs hu ho hl dp' ((ctrl.2 s hs).2 x ⟨hl,hr⟩).2.2
  have l : X*tail (ℓ*d*X) (Quadratic.w s √(a/X)) ≤ 9*B*ca :=
    tail_bound ha (by linarith) ea
  have r : X*tail (ℓ*d*X) (Quadratic.w s √(b/X)) ≤ 9*B*cb :=
    tail_bound (by linarith) hb eb
  have bound : |slope ℓ u v ω a-q| ≤ 2*V := by
    rw [abs_of_nonneg (sub_nonneg.mpr h.2)]
    have low := (g.slope_bounds g.ab h3).1
    have high := (g.slope_bounds (le_refl a) (g.ab.trans h3)).2
    unfold V
    linarith only [low,high,h.1,g.sp]
  have e : 4/(ℓ*d) ≤ 32*(1+1/V)*ca := correction_le dp' vp lo g.wp bound
  have cbp : 0 ≤ cb := by
    unfold cb endpoint
    split
    · exact zero_le_one.trans g.wp
    · positivity
  have cp : 0 ≤ ca+cb := g.cost_nn q
  have c₀ : 4/(ℓ*d) ≤ 32*(1+1/V)*(ca+cb) :=
    e.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right cbp) (by positivity))
  rw [g.error_eq α h]
  apply (mul_le_mul_of_nonneg_left (model_estimate ctrl hs (mul_pos dp' xp) ha al bl hb)
    xp.le).trans
  change X*(4*B/(ℓ*d*X)+B*(tail (ℓ*d*X) (Quadratic.w s √(a/X))+tail (ℓ*d*X) (Quadratic.w s √(b/X)))) ≤
    price B V*(ca+cb)
  rw [mul_add,show X*(4*B/(ℓ*d*X)) = B*(4/(ℓ*d)) by field_simp,price]
  linarith only [mul_le_mul_of_nonneg_left c₀ bp.le,
    mul_le_mul_of_nonneg_left (add_le_add l r) bp.le,cp]

theorem mode_error (α q : ℝ) (ctrl : Controls B) :
    ‖mode ℓ α u v ω a b q -
      (if slope ℓ u v ω b ≤ q ∧ q ≤ slope ℓ u v ω a then response ℓ α u v ω q else 0)‖ ≤
      price B (size ℓ u a)*cost ℓ u v ω a b q := by
  split
  · exact g.inside α ctrl (by assumption)
  · rename_i hout
    rw [sub_zero]
    have bp := zero_lt_one.trans_le ctrl.1
    have sp := g.sp
    exact (g.outer α q hout).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by positivity)) (g.cost_nn q))

end Data
end GaussCircle.Arc.Third
