module

public import GaussCircle.ArcTorus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-! The one-dimensional interval packet has finite, positive tenth moment. -/
@[expose] public noncomputable section
namespace GaussCircle.Arc.Horizontal.Plane
open MeasureTheory CommonPrime

def line (δ x : ℝ) : ℂ := ∫ u in Set.Icc (-δ) δ, osc (x*u)

private theorem continuous_line (δ : ℝ) : Continuous (line δ) := by
  refine continuous_parametric_integral_of_continuous (f := fun x u : ℝ => osc (x*u))
    ?_ isCompact_Icc
  unfold Function.uncurry osc
  fun_prop

private theorem line_decay {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    ‖line δ x‖ * ‖x‖ ≤ 1 / Real.pi := by
  by_cases hx : x = 0
  · rw [hx, norm_zero, mul_zero]
    positivity
  let c : ℂ := x * (2 * Real.pi * Complex.I)
  have hc : c ≠ 0 := by
    simp [c, hx, Real.pi_ne_zero, Complex.I_ne_zero]
  have he (u : ℝ) : osc (x*u) = Complex.exp (c * u) := by
    unfold osc c
    rw [Complex.ofReal_mul, mul_right_comm]
  have hline : line δ x * c = osc (x*δ) - osc (x*(-δ)) := by
    unfold line
    simp_rw [he]
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (neg_le_self hδ.le),
      integral_exp_mul_complex hc, div_mul_cancel₀ _ hc]
  have h := norm_sub_le (osc (x*δ)) (osc (x*(-δ)))
  rw [← hline, osc_norm, osc_norm, norm_mul] at h
  simp only [c, norm_mul, Complex.norm_real, Complex.norm_two, Complex.norm_I, mul_one,
    Real.norm_eq_abs, abs_of_pos Real.pi_pos] at h
  rw [le_div_iff₀ Real.pi_pos, Real.norm_eq_abs]
  linarith only [h]

theorem line_integrable {δ : ℝ} (hδ : 0 < δ) :
    Integrable (fun x : ℝ => ‖line δ x‖^10) volume := by
  have hi := integrable_one_add_norm (E := ℝ) (μ := volume) (r := ((10 : ℕ) : ℝ))
    (by norm_num)
  refine (hi.const_mul ((2*δ + 1 / Real.pi)^10)).mono'
    (((continuous_line δ).norm.pow 10).aestronglyMeasurable) (Filter.Eventually.of_forall ?_)
  intro x
  have hb : ‖line δ x‖ ≤ 2*δ := by
    unfold line
    apply (norm_integral_le_integral_norm _).trans
    simp only [osc_norm, setIntegral_const, Real.volume_real_Icc_of_le (neg_le_self hδ.le),
      smul_eq_mul, mul_one]
    linarith
  rw [Real.norm_of_nonneg (by positivity), Real.rpow_neg (by positivity), Real.rpow_natCast,
    ← div_eq_mul_inv, ← div_pow]
  apply pow_le_pow_left₀ (_root_.norm_nonneg _)
  rw [le_div_iff₀ (by positivity), mul_add, mul_one]
  exact add_le_add hb (line_decay hδ x)

theorem line_mass {δ : ℝ} (hδ : 0 < δ) : 0 < ∫ x : ℝ, ‖line δ x‖^10 := by
  refine integral_pos_of_integrable_nonneg_nonzero (x := 0)
    ((continuous_line δ).norm.pow 10) (line_integrable hδ) (fun _ => by positivity) ?_
  simp only [line, zero_mul, osc, Complex.ofReal_zero, Complex.exp_zero, setIntegral_const,
    Real.volume_real_Icc_of_le (neg_le_self hδ.le), norm_smul, norm_one, mul_one,
    sub_neg_eq_add, ← two_mul, Real.norm_of_nonneg (by positivity : 0 ≤ 2*δ)]
  positivity

end GaussCircle.Arc.Horizontal.Plane
