/-
Copyright 2026 AnalyticNumberTheory-Lean contributors
Licensed under the Apache License, Version 2.0 (see ../../Recovery/LICENSE).
Adapted from lixiang90/AnalyticNumberTheory-Lean, revision 1214d41,
ExponentialSums/ReciprocalTransform.lean. Modified for the local character,
shifted endpoints and a separate cost for frequencies within unit distance.
See PROVENANCE.md for details.
-/
module

public import GaussCircle.Dual.Poisson.IntegralTests
public import GaussCircle.Dual.HighEndpoints
public import GaussCircle.VanDerCorput
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds

/-! Nonstationary reciprocal modes. The curvature estimate is used
only for the bounded number of frequencies near an endpoint. -/
set_option maxHeartbeats 1000000
@[expose] public noncomputable section
namespace GaussCircle.Dual.Poisson
open Set VanDerCorput Pair.High

private theorem reciprocal_phase_derivatives {a b : ℝ} (ha : 0<a) (A v : ℝ) :
    (∀ t∈Icc a b,HasDerivAt (fun u : ℝ => 2*Real.pi*(A/u+v*u))
      (2*Real.pi*(v-A/t^2)) t) ∧
    (∀ t∈Icc a b,HasDerivAt (fun u : ℝ => 2*Real.pi*(v-A/u^2))
      (4*Real.pi*A/t^3) t) ∧ ContinuousOn (fun t : ℝ => 4*Real.pi*A/t^3) (Icc a b) := by
  have hp {t : ℝ} (ht : t∈Icc a b) := ha.trans_le ht.1
  refine ⟨?_,?_,ContinuousOn.div (f:=fun _ : ℝ => 4*Real.pi*A) (g:=fun t : ℝ => t^3) continuousOn_const (continuousOn_id.pow 3) (fun t ht => pow_ne_zero 3 (hp ht).ne')⟩
  · intro t ht
    have h : HasDerivAt (fun u : ℝ => A/u) (-A/t^2) t := by
      simpa only [id_eq,zero_mul,mul_one,zero_sub] using
        (hasDerivAt_const t A).fun_div (hasDerivAt_id t) (hp ht).ne'
    apply ((h.fun_add ((hasDerivAt_id t).const_mul v)).const_mul (2*Real.pi)).congr_deriv
    ring
  · intro t ht
    have h := (hasDerivAt_const t A).fun_div (hasDerivAt_pow 2 t) (pow_ne_zero _ (hp ht).ne')
    apply ((h.const_sub v).const_mul (2*Real.pi)).congr_deriv
    field_simp [(hp ht).ne']; ring

private theorem reciprocal_phase_abs {a b A v : ℝ} (ha : 0<a) (hab : a≤b) (hA : 0<A) :
    ‖∫ t in a..b,e (A/t+v*t)‖ ≤ 8*Real.sqrt (b^3/A) := by
  have hb := ha.trans_le hab
  obtain ⟨h,h',hc⟩ := reciprocal_phase_derivatives (b:=b) ha A v
  have hz : 0<A/b^3 := by positivity
  have H := vanDerCorput_integral_second_deriv hab hz h h' hc (fun t ht => by
    have hp := ha.trans_le ht.1
    rw [abs_of_nonneg (by positivity : 0≤4*Real.pi*A/t^3)]
    have hg : A/b^3≤A/t^3 := by gcongr; exact ht.2
    apply hg.trans; apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith only [mul_nonneg (sub_nonneg.mpr Real.pi_gt_three.le) hA.le,hA])
  have hid : 8/Real.sqrt (A/b^3)=8*Real.sqrt (b^3/A) := by
    rw [Real.sqrt_div hA.le,Real.sqrt_div (by positivity),div_div_eq_mul_div]; ring
  simpa only [e_as_exp,mul_comm Complex.I,hid] using H

private theorem reciprocal_phase_first {a b A v δ : ℝ} (ha : 0<a) (hab : a≤b)
    (hA : 0<A) (hδ : 0<δ) (hgap : ∀ t∈Icc a b,δ≤|v-A/t^2|) :
    ‖∫ t in a..b,e (A/t+v*t)‖ ≤ 1/δ := by
  obtain ⟨h,h',hc⟩ := reciprocal_phase_derivatives (b:=b) ha A v
  have H := vanDerCorput_integral_first_deriv hab (show 0<2*Real.pi*δ by positivity) h h' hc
    (Or.inl (fun t ht => by have := ha.trans_le ht.1; positivity))
    (fun t ht => by rw [abs_mul,abs_of_pos (by positivity : 0<2*Real.pi)]; gcongr; exact hgap t ht)
  have hb : 4/(2*Real.pi*δ) ≤ 1/δ := by
    apply (div_le_div_iff₀ (by positivity) hδ).mpr
    nlinarith only [mul_nonneg (sub_nonneg.mpr Real.pi_gt_three.le) hδ.le,hδ]
  simpa only [e_as_exp,mul_comm Complex.I] using H.trans hb


theorem outside_slope {a b A v W : ℝ} (ha : 0<a) (hab : a≤b) (hA : 0<A)
    (hw : 1 ≤ W) (hg : Real.sqrt (b^3/A) ≤ W) (out : ¬ (A/b^2≤v ∧ v≤A/a^2)) :
    ‖∫ t in a..b,e (A/t+v*t)‖ ≤ 8*(endpoint W (A/a^2-v)+endpoint W (A/b^2-v)) := by
  have hb := ha.trans_le hab
  have nn (d : ℝ) : 0 ≤ endpoint W d := by
    unfold endpoint
    split
    · linarith only [hw]
    · positivity
  have bound {x : ℝ} (gap : ∀ t ∈ Icc a b, |x| ≤ |v-A/t^2|) :
      ‖∫ t in a..b,e (A/t+v*t)‖ ≤ 8*endpoint W x := by
    rw [endpoint]
    split
    · exact (reciprocal_phase_abs ha hab hA).trans (by gcongr)
    · rename_i hx
      have hx' : 0 < |x| := lt_trans zero_lt_one (not_le.mp hx)
      apply (reciprocal_phase_first ha hab hA hx' gap).trans
      exact le_mul_of_one_le_left (by positivity) (by norm_num)
  rw [mul_add]
  rw [not_and_or,not_le,not_le] at out
  rcases out with l|u
  · apply le_add_of_nonneg_of_le (mul_nonneg (by norm_num) (nn _))
    apply bound
    intro t ht
    have hp := ha.trans_le ht.1
    have h : A/b^2 ≤ A/t^2 := by gcongr; exact ht.2
    rw [abs_of_pos (sub_pos.mpr l), abs_of_neg (sub_neg.mpr (l.trans_le h))]
    linarith only [h]
  · apply le_add_of_le_of_nonneg _ (mul_nonneg (by norm_num) (nn _))
    apply bound
    intro t ht
    have hp := ha.trans_le ht.1
    have h : A/t^2 ≤ A/a^2 := by gcongr; exact ht.1
    rw [abs_of_neg (sub_neg.mpr u), abs_of_pos (sub_pos.mpr (h.trans_lt u))]
    linarith only [h]

end GaussCircle.Dual.Poisson
