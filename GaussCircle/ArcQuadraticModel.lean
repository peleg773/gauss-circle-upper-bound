module

public import GaussCircle.ArcQuadraticSmooth
public import GaussCircle.ArcQuadraticJet
public import GaussCircle.Dual.HighCorrection
public import GaussCircle.Dual.Poisson.Fresnel

/-! The normalized oscillatory integral of the third transform.
The bounds are uniform over both signs of the perturbation, and
the saddle may coincide with either or both endpoints. -/
set_option maxHeartbeats 1200000
@[expose] public noncomputable section
namespace GaussCircle.Arc.Quadratic
open Real Set

def Controls (B : ℝ) : Prop :=
  1 ≤ B ∧ ∀ s : ℝ, |s| ≤ 1/16 → M s ≤ B ∧
    ∀ x ∈ Icc (1/2 : ℝ) 2, |c s x| ≤ B ∧ |deriv (c s) x| ≤ B ∧ jac s x ≤ B

def tail (L y : ℝ) := (√L)⁻¹*(3/(1+√L*|y|))

theorem model_estimate {a b s L B : ℝ} (g : Controls B) (hs : |s| ≤ 1/16) (lp : 0 < L)
    (ha : 1/2 ≤ a) (al : a ≤ 1) (bl : 1 ≤ b) (hb : b ≤ 2) :
    ‖model s L a b - main s L‖ ≤ 4*B/L + B*(tail L (w s a)+tail L (w s b)) := by
  have pos {x : ℝ} (h : x ∈ Icc a b) : 1/2 ≤ x := ha.trans h.1
  have jet (x : ℝ) (h : x ∈ Icc a b) := c_jet hs (pos h)
  have bp := zero_lt_one.trans_le g.1
  obtain ⟨amp,bd⟩ := g.2 s hs
  have h₁ := Dual.Pair.High.weighted_correction
    (M:=M s) (w:=w s) (d:=jac s) (c:=c s) (c':=deriv (c s))
    (fun x => 2*x) (by fun_prop) (al.trans bl) (by linarith) lp bp
    (fun _ h => w_jet hs (pos h)) (fun x h => (jet x h).1)
    (fun x h => (jet x h).2.2.continuousWithinAt)
    (fun x h => (jet x h).2.1.continuousWithinAt)
    (fun x h => let j := bd x ⟨ha.trans h.1,h.2.trans hb⟩; ⟨j.1,j.2.1⟩)
    (fun _ h => amplitude_identity hs (pos h))
  have wa : w s a ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr al) (sqrt_nonneg _)
  have wb : 0 ≤ w s b := mul_nonneg (sub_nonneg.mpr bl) (sqrt_nonneg _)
  have h₂ := Dual.Poisson.negative_fresnel_uniform wa wb lp
  have he : tail L (w s a)+tail L (w s b) =
      (√L)⁻¹*(3/(1-√L*w s a)+3/(1+√L*w s b)) := by
    rw [tail,tail,abs_of_nonpos wa,abs_of_nonneg wb,mul_neg,← sub_eq_add_neg,mul_add]
  rw [he]
  apply (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
  refine add_le_add h₁ ?_
  rw [main,mul_assoc (M s:ℂ),← mul_sub,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (by unfold M; positivity : 0 ≤ M s)]
  exact mul_le_mul amp h₂ (norm_nonneg _) bp.le

end GaussCircle.Arc.Quadratic
