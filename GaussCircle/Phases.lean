module

public import GaussCircle.Parameters

/-! Exact algebra of the two changes of phase. -/
@[expose] public noncomputable section
namespace GaussCircle

/-- Equation (7) with t = s - c, z = S₀ - c and d = V - c.
The first summand on the right is the affine part removed by translation. -/
theorem freezing (U t z d : ℝ) (ht : t ≠ 0) (hz : z ≠ 0)
    (htd : t - d ≠ 0) (hzd : z - d ≠ 0) :
    let A := U*(1 - 4*d/z) / (1 - d/z)^4
    let B := U*d / (1 - d/z)^4
    U/(t-d) - (A/t + B/t^2) =
      U*d^2*(4*z - d - t)/(z-d)^4 + U*d^2*(t-z)^4/((z-d)^4*(t-d)*t^2) := by
  dsimp only
  rw [show 1 - d/z = (z-d)/z by field_simp]
  field_simp
  ring

/-- Inverse vertical coordinate in the proof of (9). -/
theorem inverse_vertical (U z d : ℝ) (hU : U ≠ 0) (hz : z ≠ 0) (hzd : z-d ≠ 0) :
    let A := U*(1 - 4*d/z) / (1 - d/z)^4
    let B := U*d / (1 - d/z)^4
    z*B/(z*A + 4*B) = d := by
  dsimp only
  have hn : 1 - d/z ≠ 0 := by
    rw [show 1 - d/z = (z-d)/z by field_simp]
    exact div_ne_zero hzd hz
  have he : z*(U*(1 - 4*d/z)/(1 - d/z)^4) + 4*(U*d/(1-d/z)^4) =
      z*U/(1-d/z)^4 := by field_simp; ring
  rw [he]
  field_simp

/-- The exact second-order remainder at the saddle in Lemma 7. -/
theorem saddle (a z : ℝ) (hz : z ≠ 0) (ha : z^3 - z^2 = -a/2) :
    2*z - z^2 + a/z = 1 + a + a^2*((2*z-1)/(4*z^4)) := by
  have he : a = 2*z^2*(1-z) := by linarith
  rw [he]
  field_simp
  ring

/-- Recover the phase scale and the explicit factor multiplying the residual. -/
theorem saddle_scaled (l u d ω z : ℝ) (hu : u ≠ 0) (hd : d ≠ 0) (hz : z ≠ 0)
    (ha : z^3 - z^2 = -(ω*d^2/u)/2) :
    l*u/d * (2*z - z^2 + (ω*d^2/u)/z) =
    l*u/d + l*ω*d + l*ω^2*d^3/u * ((2*z-1)/(4*z^4)) := by
  rw [saddle _ _ hz ha]
  field_simp

end GaussCircle
