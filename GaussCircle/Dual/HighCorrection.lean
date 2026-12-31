/-
Copyright 2026 AnalyticNumberTheory-Lean contributors
Licensed under the Apache License, Version 2.0 (see ../Recovery/LICENSE).
Adapted from lixiang90/AnalyticNumberTheory-Lean, revision 1214d41,
ExponentialSums/ReciprocalStationaryPhase.lean.
Modified for Lean 4.35 and GaussCircle.e, with a negative quadratic phase
and a general bounded multiplier and derivative on a short interval.
The weight is any continuous function satisfying the correction identity.
-/
module

public import GaussCircle.Dual.HighModes
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Control the Jacobian correction in the quadratic coordinate of a high mode. -/

public noncomputable section
namespace GaussCircle.Dual.Pair.High
open Real VanDerCorput

/-- The factor `w * d` in the Jacobian error allows integration by parts
even at a zero of the quadratic coordinate. -/
theorem weighted_correction {a b L B M : ℝ} {w d c c' : ℝ → ℝ}
    (f : ℝ → ℝ) (hf : Continuous f)
    (hab : a ≤ b) (len : b-a ≤ 2) (lp : 0 < L) (bp : 0 < B)
    (dw : ∀ x ∈ Set.Icc a b, HasDerivAt w (d x) x)
    (dc : ∀ x ∈ Set.Icc a b, HasDerivAt c (c' x) x)
    (hd : ContinuousOn d (Set.Icc a b)) (hc : ContinuousOn c' (Set.Icc a b))
    (bd : ∀ x ∈ Set.Icc a b, |c x| ≤ B ∧ |c' x| ≤ B)
    (eq : ∀ x ∈ Set.Icc a b, f x - M*d x = c x*w x*d x) :
    ‖(∫ x in a..b, ((f x : ℝ) : ℂ)*e (-(L*(w x)^2))) -
      (M:ℂ)*(∫ y in w a..w b, e (-(L*y^2)))‖ ≤ 4*B/L := by
  rw [← Set.uIcc_of_le hab] at dw dc hd hc bd eq
  let g (x : ℝ) := e (-(L*(w x)^2))
  let K : ℂ := -4*π*Complex.I*L
  let g' (x : ℝ) := K*(w x*d x : ℝ)*g x
  have dg (x : ℝ) (hx : x ∈ Set.uIcc a b) : HasDerivAt g (g' x) x := by
    have h := (((dw x hx).pow 2).const_mul L).neg
    apply (h.ofReal_comp.const_mul (2*(π:ℂ)*Complex.I)).cexp.congr_deriv
    dsimp [g', g, K, e]
    push_cast
    ring
  have hw : ContinuousOn w (Set.uIcc a b) := fun x hx =>
    (dw x hx).continuousAt.continuousWithinAt
  have hg : ContinuousOn g (Set.uIcc a b) := fun x hx =>
    (dg x hx).continuousAt.continuousWithinAt
  have hg' : ContinuousOn g' (Set.uIcc a b) :=
    (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn (hw.mul hd))).mul hg
  -- Pull back the model integral, then absorb the Jacobian error into g'.
  have subst : (∫ x in a..b, (d x:ℂ)*g x) = ∫ y in w a..w b, e (-(L*y^2)) := by
    simpa only [Complex.real_smul, Function.comp_def, g] using
      intervalIntegral.integral_deriv_smul_comp dw hd
        (g := fun y => e (-(L*y^2))) (by unfold e; fun_prop)
  have ident : K*((∫ x in a..b, ((f x : ℝ) : ℂ)*g x) -
      (M:ℂ)*(∫ y in w a..w b, e (-(L*y^2)))) = ∫ x in a..b, (c x:ℂ)*g' x := by
    have h₁ : ContinuousOn (fun x => ((f x : ℝ) : ℂ)*g x) (Set.uIcc a b) :=
      ContinuousOn.mul (Complex.continuous_ofReal.comp hf).continuousOn hg
    have h₂ : ContinuousOn (fun x => (M:ℂ)*((d x:ℂ)*g x)) (Set.uIcc a b) :=
      continuousOn_const.mul ((Complex.continuous_ofReal.comp_continuousOn hd).mul hg)
    rw [← subst, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub h₁.intervalIntegrable h₂.intervalIntegrable,
      ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x hx
    dsimp only [g']
    rw [← mul_assoc (M:ℂ), ← sub_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sub, eq x hx]
    push_cast
    ring
  have unit (x : ℝ) : ‖g x‖ = 1 := norm_e _
  have edge (x : ℝ) (hx : x ∈ Set.uIcc a b) : ‖(c x:ℂ)*g x‖ ≤ B := by
    rw [norm_mul, unit, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact (bd x hx).1
  have rem : ‖∫ x in a..b, (c' x:ℂ)*g x‖ ≤ B*2 := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := B) ?_).trans ?_
    · intro x hx
      rw [norm_mul, unit, mul_one, Complex.norm_real, Real.norm_eq_abs]
      exact (bd x (Set.uIoc_subset_uIcc hx)).2
    · rw [abs_of_nonneg (sub_nonneg.mpr hab)]
      exact mul_le_mul_of_nonneg_left len bp.le
  have parts : ‖∫ x in a..b, (c x:ℂ)*g' x‖ ≤ 4*B := by
    rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (u := fun x => (c x:ℂ)) (u' := fun x => (c' x:ℂ))
      (fun x hx => (dc x hx).ofReal_comp) dg
      (Complex.continuous_ofReal.comp_continuousOn hc).intervalIntegrable hg'.intervalIntegrable]
    refine (norm_sub_le ..).trans ((add_le_add ((norm_sub_le ..).trans
      (add_le_add (edge b Set.right_mem_uIcc) (edge a Set.left_mem_uIcc))) rem).trans_eq ?_)
    ring
  have scale : L ≤ ‖K‖ := by
    simp only [K, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_of_nonneg lp.le, Real.norm_of_nonneg pi_pos.le]
    nlinarith only [lp, mul_le_mul_of_nonneg_right two_le_pi lp.le]
  apply (le_div_iff₀ lp).mpr
  rw [mul_comm]
  apply (mul_le_mul_of_nonneg_right scale (norm_nonneg _)).trans
  rw [← norm_mul, ident]
  exact parts

/-- Specialization to the ninth-root substitution of §7.2. -/
theorem correction {a b L B M : ℝ} {w d c c' : ℝ → ℝ}
    (hab : a ≤ b) (len : b-a ≤ 2) (lp : 0 < L) (bp : 0 < B)
    (dw : ∀ x ∈ Set.Icc a b, HasDerivAt w (d x) x)
    (dc : ∀ x ∈ Set.Icc a b, HasDerivAt c (c' x) x)
    (hd : ContinuousOn d (Set.Icc a b)) (hc : ContinuousOn c' (Set.Icc a b))
    (bd : ∀ x ∈ Set.Icc a b, |c x| ≤ B ∧ |c' x| ≤ B)
    (eq : ∀ x ∈ Set.Icc a b, 9*x^8 - M*d x = c x*w x*d x) :
    ‖(∫ x in a..b, ((9*x^8 : ℝ) : ℂ)*e (-(L*(w x)^2))) -
      (M:ℂ)*(∫ y in w a..w b, e (-(L*y^2)))‖ ≤ 4*B/L :=
  weighted_correction (fun x => 9*x^8) (by fun_prop) hab len lp bp dw dc hd hc bd eq

end GaussCircle.Dual.Pair.High
