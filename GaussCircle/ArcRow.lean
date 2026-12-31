module

public import GaussCircle.ArcQuadraticGap
public import GaussCircle.Dual.Poisson.Sharp
public import GaussCircle.Dual.Poisson.IntegralTests
public import GaussCircle.Dual.HighEndpoints

/-! A row of Lemma 7 with fixed positive ℓ. Reduce ℓv modulo one
before choosing the finite Poisson interval. The left endpoint a
is used to measure the size of the derivative and curvature. -/
@[expose] public noncomputable section
namespace GaussCircle.Arc.Third
open Real

def size (ℓ u a : ℝ) := ℓ*√u/√a
def slope (ℓ u v ω k : ℝ) := ℓ*(√u/√k - ω*√u/(2*(√k)^3) + v)
def bend (ℓ u ω k : ℝ) := -(ℓ*√u*(2*k-3*ω)/(4*(√k)^5))
def extent (ℓ u a : ℝ) := 2*size ℓ u a+1
def width (ℓ u a : ℝ) := 1+√(a/size ℓ u a)

structure Data (ℓ u v ω a b : ℝ) : Prop where
  lp : 0 < ℓ
  up : 0 < u
  ap : 1 ≤ a
  ab : a ≤ b
  ba : b ≤ 2*a
  small : |ω| ≤ a/128
  lo : 0 ≤ ℓ*v
  hi : ℓ*v ≤ 1

variable {ℓ u v ω a b : ℝ}
namespace Data
variable (g : Data ℓ u v ω a b)
include g

theorem pos : 0 < a := zero_lt_one.trans_le g.ap
theorem sp : 0 < size ℓ u a := div_pos (mul_pos g.lp (sqrt_pos.mpr g.up)) (sqrt_pos.mpr g.pos)
theorem ep : 1 ≤ extent ℓ u a := by unfold extent; linarith only [g.sp]
theorem wp : 1 ≤ width ℓ u a := le_add_of_nonneg_right (sqrt_pos.mpr (div_pos g.pos g.sp)).le

theorem slope_gap (q k : ℝ) :
    slope ℓ u v ω k - q = Quadratic.gap ℓ u (q/ℓ-v) ω k := by
  unfold slope Quadratic.gap
  have hp := g.lp
  field_simp
  ring

end Data
end GaussCircle.Arc.Third
