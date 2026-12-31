module

public import GaussCircle.ArcSaddle
public import GaussCircle.Disk
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Lemma 7. In the coordinate k = X x² at the true saddle X,
the phase difference is exactly -ℓdX times the square of w.
The coefficient c extends across x = 1 by cancellation. -/
@[expose] public noncomputable section
namespace GaussCircle.Arc.Quadratic
open Real

def root (s x : ℝ) := √(1-s/x)
def weight (s x : ℝ) := 1-s*(x+1)/(2*x^2)
def w (s x : ℝ) := (x-1)*root s x
def jac (s x : ℝ) := weight s x / root s x
def M (s : ℝ) := 2/√(1-s)
def c (s x : ℝ) :=
  2/(√(1-s)*weight s x*root s x) *
    (√(1-s)*root s x + √(1-s)*s/(x*(root s x+√(1-s))) - s*(2*x+1)/(2*x^2))

def model (s L a b : ℝ) :=
  ∫ x in a..b, ((2*x : ℝ) : ℂ)*e (-(L*(w s x)^2))

def main (s L : ℝ) := (M s:ℂ)*(((√(2*L))⁻¹:ℝ):ℂ)*e (-1/8)

theorem positive {s x : ℝ} (hs : |s| ≤ 1/16) (hx : 1/2 ≤ x) :
    0 < x ∧ 0 < 1-s ∧ 0 < 1-s/x ∧ 0 < weight s x := by
  have su := (abs_le.mp hs).2
  have xp : 0 < x := by linarith
  refine ⟨xp,by linarith,sub_pos.mpr ((div_lt_iff₀ xp).mpr (by linarith)),?_⟩
  unfold weight
  apply sub_pos.mpr
  apply (div_lt_iff₀ (by positivity)).mpr
  nlinarith only [mul_le_mul_of_nonneg_right su (show 0 ≤ x+1 by linarith),hx,sq_nonneg (x-1/2)]

end GaussCircle.Arc.Quadratic
