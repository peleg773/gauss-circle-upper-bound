module

public import GaussCircle.ArcQuadratic
public import GaussCircle.VanDerCorput
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! Exact quadratic substitution for a positive stationary point.
The coordinate includes the inverse square root perturbation. -/
set_option maxHeartbeats 1500000
@[expose] public noncomputable section
namespace GaussCircle.Arc.Quadratic
open Real VanDerCorput

variable {X u ω d s a b x : ℝ}

theorem phase (ℓ α : ℝ) (xp : 0 < X) (hs : |s| ≤ 1/16)
    (hu : √u = d*√X*(1+s/2)) (ho : ω*√u = s*d*X*√X) (hx : 1/2 ≤ x) :
    thirdPhase ℓ α u d ω (X*x^2) =
      thirdPhase ℓ α u d ω X - ℓ*d*X*(w s x)^2 := by
  obtain ⟨hp,_,sp,_⟩ := positive hs hx
  have hsp := Real.sqrt_pos.mpr xp
  rw [thirdPhase,thirdPhase,ho,hu,sqrt_mul xp.le,sqrt_sq hp.le,w,mul_pow (x-1),root,
    Real.sq_sqrt sp.le]
  field_simp
  ring_nf
  rw [Real.sq_sqrt xp.le]
  ring

theorem integral_eq (ℓ α : ℝ) (xp : 0 < X) (hs : |s| ≤ 1/16)
    (hu : √u = d*√X*(1+s/2)) (ho : ω*√u = s*d*X*√X) (ha : 1/2 ≤ a) (hab : a ≤ b) :
    (∫ k in (X*a^2)..(X*b^2), e (thirdPhase ℓ α u d ω k)) =
      (X:ℂ)*e (thirdPhase ℓ α u d ω X)*model s (ℓ*d*X) a b := by
  let f (x : ℝ) := X*x^2
  let f' (x : ℝ) := X*(2*x)
  let F (k : ℝ) := e (thirdPhase ℓ α u d ω k)
  have hf (x : ℝ) (_ : x ∈ Set.uIcc a b) : HasDerivAt f (f' x) x := by
    simpa only [f',Nat.cast_ofNat, Nat.reduceSub,pow_one] using (hasDerivAt_pow 2 x).const_mul X
  have hc : ContinuousOn F (f '' Set.uIcc a b) := by
    rintro _ ⟨x,hx,rfl⟩
    rw [Set.uIcc_of_le hab] at hx
    have p : 0 < x := by linarith only [ha,hx.1]
    have cont := (thirdPhase_derivative ℓ α u d ω
      (show 0 < f x by unfold f; positivity)).continuousAt
    exact ((show Continuous e by unfold e; fun_prop).continuousAt.comp cont).continuousWithinAt
  have ch := intervalIntegral.integral_deriv_smul_comp' hf (by unfold f'; fun_prop) hc
  change (∫ k in f a..f b, F k) = _
  rw [← ch,model,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [Set.uIcc_of_le hab] at hx
  dsimp only [Function.comp_apply,F,f,f']
  rw [Complex.real_smul,phase ℓ α xp hs hu ho (ha.trans hx.1),sub_eq_add_neg
    (thirdPhase ℓ α u d ω X),e_add]
  push_cast
  ring

end GaussCircle.Arc.Quadratic
