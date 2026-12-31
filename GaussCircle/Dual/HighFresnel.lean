module

public import GaussCircle.Dual.HighCoordinate
public import GaussCircle.Dual.HighCorrection
public import GaussCircle.Dual.HighCompact
public import GaussCircle.Dual.Poisson.Fresnel

/-! A single integral in the normalized ninth-root coordinate. The same
constant works for every ratio down to the limiting parameter zero. -/
set_option maxHeartbeats 1600000
@[expose] public noncomputable section
namespace GaussCircle.Dual.Pair.High.Shape
open Real Set

def model (s L a b : ℝ) :=
  ∫ z in a..b, ((9*z^8 : ℝ) : ℂ)*e (-(L*(w s z)^2))

def main (s L : ℝ) := (M s:ℂ)*(((√(2*L))⁻¹:ℝ):ℂ)*e (-1/8)

structure Control (s B : ℝ) : Prop where
  bp : 1 ≤ B
  sp : 0 < s
  amp : M s ≤ B
  bounds : ∀ z ∈ Icc (1/2:ℝ) 2, |c s z| ≤ B ∧ |deriv (c s) z| ≤ B ∧ d s z ≤ B

theorem controls : ∃ B : ℝ, 1 ≤ B ∧ ∀ s : ℝ, 0 < s → s ≤ 1 → Control s B := by
  obtain ⟨B,bp,u⟩ := uniform
  exact ⟨B,bp,fun s hs hu => ⟨bp,hs,(u s hs hu).1,(u s hs hu).2⟩⟩

variable {a b s L B : ℝ}

theorem w_neg (hs : 0 < s) (ha : 1/2 ≤ a) (al : a < 1) : w s a < 0 :=
  mul_neg_of_neg_of_pos (sub_neg.mpr al) (sqrt_pos.mpr (shape_pos hs.le (by linarith)))

theorem w_pos (hs : 0 < s) (bl : 1 < b) : 0 < w s b :=
  mul_pos (sub_pos.mpr bl) (sqrt_pos.mpr (shape_pos hs.le (by linarith)))

theorem Control.estimate (g : Control s B) (lp : 0 < L)
    (ha : 1/2 ≤ a) (al : a < 1) (bl : 1 < b) (hb : b ≤ 2) :
    ‖model s L a b - main s L‖ ≤ 4*B/L + B*(3/L*(1/(-w s a)+1/w s b)) := by
  have pos {x : ℝ} (h : x ∈ Icc a b) : 0 < x := lt_of_lt_of_le (by linarith) h.1
  have jet (x : ℝ) (h : x ∈ Icc a b) := c_jet g.sp (pos h)
  have bp := zero_lt_one.trans_le g.bp
  have h₁ := correction (M:=M s) (w:=w s) (d:=d s) (c:=c s) (c':=deriv (c s))
    (al.trans bl).le (by linarith) lp bp
    (fun _ h => w_jet g.sp (pos h)) (fun x h => (jet x h).1)
    (fun x h => (jet x h).2.2.continuousWithinAt)
    (fun x h => (jet x h).2.1.continuousWithinAt)
    (fun x h => let e := g.bounds x ⟨ha.trans h.1,h.2.trans hb⟩; ⟨e.1,e.2.1⟩)
    (fun _ h => amplitude_identity g.sp (pos h))
  have h₂ := Poisson.negative_fresnel (w_neg g.sp ha al) (w_pos g.sp bl) lp
  apply (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
  refine add_le_add h₁ ?_
  rw [main,mul_assoc (M s:ℂ),← mul_sub,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (by unfold M; positivity : 0 ≤ M s)]
  exact mul_le_mul g.amp h₂ (norm_nonneg _) bp.le

end GaussCircle.Dual.Pair.High.Shape
