module

public import GaussCircle.Dual.HighModes
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Normal form of the ninth-root saddle. Write h = X z⁹ with X
the stationary harmonic. The factor s is the ratio of the two ninth
roots at X. The polynomials below are the quotients after cancelling
the exact zeros at z = 1. All identities are checked in the ring. -/
set_option maxHeartbeats 4800000
set_option maxRecDepth 4000
@[expose] public noncomputable section
namespace GaussCircle.Dual.Pair.High.Shape
open Real

def shape (s z : ℝ) :=
  8*z^7 + 7*z^6 + 6*z^5 + 5*z^4 + 4*z^3 + 3*z^2 + 2*z + 1 +
  s^1*(28*z^7 + 56*z^6 + 48*z^5 + 40*z^4 + 32*z^3 + 24*z^2 + 16*z + 8) +
  s^2*(56*z^7 + 112*z^6 + 168*z^5 + 140*z^4 + 112*z^3 + 84*z^2 + 56*z + 28) +
  s^3*(70*z^7 + 140*z^6 + 210*z^5 + 280*z^4 + 224*z^3 + 168*z^2 + 112*z + 56) +
  s^4*(56*z^7 + 112*z^6 + 168*z^5 + 224*z^4 + 280*z^3 + 210*z^2 + 140*z + 70) +
  s^5*(28*z^7 + 56*z^6 + 84*z^5 + 112*z^4 + 140*z^3 + 168*z^2 + 112*z + 56) +
  s^6*(8*z^7 + 16*z^6 + 24*z^5 + 32*z^4 + 40*z^3 + 48*z^2 + 56*z + 28) +
  s^7*(z^7 + 2*z^6 + 3*z^5 + 4*z^4 + 5*z^3 + 6*z^2 + 7*z + 8)

def weight (s z : ℝ) :=
  36*z^7 +
  s^1*(126*z^7 + 126*z^6) +
  s^2*(252*z^7 + 252*z^6 + 252*z^5) +
  s^3*(315*z^7 + 315*z^6 + 315*z^5 + 315*z^4) +
  s^4*(252*z^7 + 252*z^6 + 252*z^5 + 252*z^4 + 252*z^3) +
  s^5*(126*z^7 + 126*z^6 + 126*z^5 + 126*z^4 + 126*z^3 + 126*z^2) +
  s^6*(36*z^7 + 36*z^6 + 36*z^5 + 36*z^4 + 36*z^3 + 36*z^2 + 36*z) +
  s^7*(9*z^7/2 + 9*z^6/2 + 9*z^5/2 + 9*z^4/2 + 9*z^3/2 + 9*z^2/2 + 9*z/2 + 9/2)

def shapeGap (s z : ℝ) :=
  8*z^6 + 15*z^5 + 21*z^4 + 26*z^3 + 30*z^2 + 33*z + 35 +
  s^1*(28*z^6 + 84*z^5 + 132*z^4 + 172*z^3 + 204*z^2 + 228*z + 244) +
  s^2*(56*z^6 + 168*z^5 + 336*z^4 + 476*z^3 + 588*z^2 + 672*z + 728) +
  s^3*(70*z^6 + 210*z^5 + 420*z^4 + 700*z^3 + 924*z^2 + 1092*z + 1204) +
  s^4*(56*z^6 + 168*z^5 + 336*z^4 + 560*z^3 + 840*z^2 + 1050*z + 1190) +
  s^5*(28*z^6 + 84*z^5 + 168*z^4 + 280*z^3 + 420*z^2 + 588*z + 700) +
  s^6*(8*z^6 + 24*z^5 + 48*z^4 + 80*z^3 + 120*z^2 + 168*z + 224) +
  s^7*(z^6 + 3*z^5 + 6*z^4 + 10*z^3 + 15*z^2 + 21*z + 28)

def weightGap (s z : ℝ) :=
  36*z^7 +
  s^1*(252*z^7 + 126*z^6) +
  s^2*(756*z^7 + 504*z^6 + 252*z^5) +
  s^3*(1260*z^7 + 945*z^6 + 630*z^5 + 315*z^4) +
  s^4*(1260*z^7 + 1008*z^6 + 756*z^5 + 504*z^4 + 252*z^3) +
  s^5*(756*z^7 + 630*z^6 + 504*z^5 + 378*z^4 + 252*z^3 + 126*z^2) +
  s^6*(252*z^7 + 216*z^6 + 180*z^5 + 144*z^4 + 108*z^3 + 72*z^2 + 36*z) +
  s^7*(36*z^7 + 63*z^6/2 + 27*z^5 + 45*z^4/2 + 18*z^3 + 27*z^2/2 + 9*z + 9/2)

theorem phase_factor (s z : ℝ) :
    (1+s)^8*(z^9-1) - ((z+s)^9-(1+s)^9) = s*(z-1)^2*shape s z := by
  unfold shape
  ring

theorem slope_factor (s z : ℝ) :
    9*((1+s)^8*z^8 - (z+s)^8) = 2*s*(z-1)*weight s z := by
  unfold weight
  ring

theorem at_one (s : ℝ) : shape s 1 = 36*(1+s)^7 := by
  unfold shape
  ring

theorem shape_gap (s z : ℝ) : shape s z - shape s 1 = (z-1)*shapeGap s z := by
  unfold shape shapeGap
  ring

theorem weight_gap (s z : ℝ) : z^8*shape s 1 - weight s z = (z-1)*weightGap s z := by
  unfold weightGap shape weight
  ring

theorem shape_pos {s z : ℝ} (hs : 0 ≤ s) (hz : 0 < z) : 0 < shape s z := by
  unfold shape
  positivity

theorem weight_pos {s z : ℝ} (hs : 0 ≤ s) (hz : 0 < z) : 0 < weight s z := by
  unfold weight
  positivity

def w (s z : ℝ) := (z-1)*√(shape s z)
def d (s z : ℝ) := weight s z / √(shape s z)
def M (s : ℝ) := 9/√(shape s 1)

def c (s z : ℝ) :=
  9/(weight s z*√(shape s z)) *
    (z^8*shapeGap s z/(√(shape s z) + √(shape s 1)) + weightGap s z/√(shape s 1))

end GaussCircle.Dual.Pair.High.Shape
