module

public import GaussCircle.Dual.HighInterior
public import GaussCircle.Dual.HighFresnel

/-! Substitute h = X z⁹ in the original mode and identify the leading
term with the exact clipped response of the discrete transformation. -/
set_option maxHeartbeats 1800000
@[expose] public noncomputable section
namespace GaussCircle.Dual.Pair.High.Interior
open Real CommonPrime VanDerCorput

variable {T X s a b : ℝ} {H v : ℕ} {p : Row} {n : ℤ}
variable (g : Interior T H p v n X s a b)
include g

theorem integral_eq :
    mode T H p v n = (X:ℂ)*e (rowPhase T p v X - n*X)*Shape.model s (v*X*s) a b := by
  let f (z : ℝ) := X*z^9
  let f' (z : ℝ) := X*(9*z^8)
  let F (x : ℝ) := e (rowPhase T p v x - n*x)
  have hf (z : ℝ) (_hz : z ∈ Set.uIcc a b) : HasDerivAt f (f' z) z := by
    simpa only [f',Nat.cast_ofNat] using (hasDerivAt_pow 9 z).const_mul X
  have hc : Continuous F := by
    unfold F e rowPhase predictedShift
    fun_prop (disch := norm_num)
  have ch := intervalIntegral.integral_deriv_smul_comp hf (by unfold f'; fun_prop) hc
  have fa : f a = H := g.left
  have fb : f b = 2*H := g.right
  rw [fa,fb] at ch
  change (∫ x in (H:ℝ)..2*H, F x) = _
  rw [← ch,Shape.model,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro z hz
  rw [Set.uIcc_of_le (g.al.trans g.bl).le] at hz
  have zp : 0 < z := lt_of_lt_of_le (by linarith only [g.ha]) hz.1
  dsimp only [Function.comp_apply,F,f,f']
  rw [Complex.real_smul,g.toCenter.phase zp,sub_eq_add_neg (rowPhase T p v X - _),e_add]
  push_cast
  ring

theorem response_eq :
    response T H p v n = (X:ℂ)*e (rowPhase T p v X - n*X)*Shape.main s (v*X*s) := by
  have eq : (n.toNat:ℝ) = n := by exact_mod_cast Int.toNat_of_nonneg g.np.le
  simp only [response,g.np,ite_true,term,g.point,g.low.le,g.high,and_self,osc_eq_e,eq]
  unfold Shape.main rowPhase
  rw [← g.toCenter.amplitude]
  push_cast
  ring

theorem error_eq :
    ‖mode T H p v n - response T H p v n‖ =
    X*‖Shape.model s (v*X*s) a b - Shape.main s (v*X*s)‖ := by
  rw [g.integral_eq,g.response_eq,← mul_sub,norm_mul,norm_mul,norm_e,mul_one,Complex.norm_real,
    Real.norm_of_nonneg g.xp.le]

end GaussCircle.Dual.Pair.High.Interior
