module

public import GaussCircle.ArcQuadratic

/-! The Jacobian and the amplitude in the quadratic coordinate at the saddle. -/
@[expose] public noncomputable section
namespace GaussCircle.Arc.Quadratic
open Real

theorem w_jet {s x : ℝ} (hs : |s| ≤ 1/16) (hx : 1/2 ≤ x) :
    HasDerivAt (w s) (jac s x) x := by
  obtain ⟨xp, _, hp, _⟩ := positive hs hx
  have hr : 0 < root s x := sqrt_pos.mpr hp
  have hr2 : root s x ^ 2 = 1-s/x := sq_sqrt hp.le
  have hd : HasDerivAt (fun t => 1-s/t) (s/x^2) x := by
    simpa [neg_div] using (((hasDerivAt_const x s).fun_div (hasDerivAt_id' x) xp.ne').const_sub 1)
  have dr : HasDerivAt (root s) (s/x^2 / (2*root s x)) x := hd.sqrt hp.ne'
  have hj : jac s x = 1 * root s x + (x-1) * (s/x^2 / (2*root s x)) := by
    unfold jac weight
    field_simp
    rw [hr2]
    field_simp
    ring
  rw [hj]
  exact ((hasDerivAt_id' x).sub_const 1).mul dr

/-- Factoring the differences without dividing by `x-1` keeps the identity valid at the saddle. -/
theorem amplitude_identity {s x : ℝ} (hs : |s| ≤ 1/16) (hx : 1/2 ≤ x) :
    2*x - M s*jac s x = c s x*w s x*jac s x := by
  obtain ⟨xp, ha, hp, hw⟩ := positive hs hx
  have hr : 0 < root s x := sqrt_pos.mpr hp
  have ht : 0 < √(1-s) := sqrt_pos.mpr ha
  have dr : root s x - √(1-s) = s*(x-1)/(x*(root s x+√(1-s))) := by
    calc
      _ = (root s x ^ 2 - (√(1-s))^2)/(root s x+√(1-s)) := by
        rw [eq_div_iff (add_pos hr ht).ne']
        ring
      _ = _ := by
        rw [show root s x ^ 2 = 1-s/x from sq_sqrt hp.le, sq_sqrt ha.le]
        field_simp
        ring
  have dw : weight s x - (1-s) = s*(x-1)*(2*x+1)/(2*x^2) := by
    unfold weight
    field_simp
    ring
  calc
    _ = 2/(√(1-s)*root s x) *
        ((x-1)*(√(1-s)*root s x) + √(1-s)*(root s x-√(1-s)) - (weight s x-(1-s))) := by
      rw [mul_sub (√(1-s)) (root s x) (√(1-s)), mul_self_sqrt ha.le]
      unfold M jac
      field_simp
      ring
    _ = _ := by
      rw [dr, dw]
      unfold c w jac
      field_simp

end GaussCircle.Arc.Quadratic
