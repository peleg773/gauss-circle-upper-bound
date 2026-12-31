/-
Copyright 2026 AnalyticNumberTheory-Lean contributors
Licensed under the Apache License, Version 2.0 (see ../../Recovery/LICENSE).
Adapted from lixiang90/AnalyticNumberTheory-Lean, revision 1214d41,
ExponentialSums/ReciprocalTransform.lean. Modified for the local character,
shifted endpoints and a separate cost for frequencies within unit distance.
See PROVENANCE.md for details.
-/
module

public import GaussCircle.Dual.Poisson.Reciprocal
public import GaussCircle.Dual.Poisson.Outside
import Mathlib.Analysis.Real.Pi.Bounds

/-! The two endpoint tails of a shifted reciprocal sum. A bound
proportional to the saddle width at every frequency would multiply
that width by a logarithm. Only frequencies within distance one
of an endpoint slope are charged the full width here. -/
set_option maxHeartbeats 1100000
@[expose] public noncomputable section
namespace GaussCircle.Dual.Poisson
open Pair.High

private theorem saddle_endpoint_error {r v t W : ℝ} (hr : 0<r) (hv : 0<v)
    (ht : 0<t) (hrt : r≤3*t) (hw : Real.sqrt r*(Real.sqrt v)⁻¹ ≤ W) :
    (Real.sqrt r*(Real.sqrt v)⁻¹) * (3/(1+Real.sqrt v*|reciprocalSaddleCoordinate r t|)) ≤
      24*endpoint W (v*r^2/t^2-v) := by
  let M := Real.sqrt r*(Real.sqrt v)⁻¹
  let d := Real.sqrt v*|reciprocalSaddleCoordinate r t|
  let h := |v-v*r^2/t^2|
  have hM : 0≤M := by dsimp [M]; positivity
  have hd : 0≤d := by dsimp [d]; positivity
  have hh : 0≤h := abs_nonneg _
  have hsr := Real.sqrt_pos.mpr hr
  have hst := Real.sqrt_pos.mpr ht
  have hsv := Real.sqrt_pos.mpr hv
  have h₁ : Real.sqrt r/Real.sqrt t≤2 := by
    apply (div_le_iff₀ hst).mpr
    nlinarith only [Real.sq_sqrt hr.le,Real.sq_sqrt ht.le,hrt,ht,hsr,hst,sq_nonneg (Real.sqrt r-2*Real.sqrt t)]
  have h₂ : (t+r)/t≤4 := (div_le_iff₀ ht).mpr (by linarith)
  have hdist : h = v*|t-r| *(t+r)/t^2 := by
    dsimp only [h]
    rw [show v-v*r^2/t^2=v*(t-r)*(t+r)/t^2 by field_simp; ring,
      abs_div,abs_mul,abs_mul,abs_of_pos hv,abs_of_pos (add_pos ht hr),abs_of_nonneg (sq_nonneg t)]
  have hid : M*h = d*((Real.sqrt r/Real.sqrt t)*((t+r)/t)) := by
    rw [hdist]
    dsimp only [M,d,reciprocalSaddleCoordinate]
    rw [abs_div,abs_of_pos hst]
    field_simp
    ring_nf; rw [Real.sq_sqrt ht.le,Real.sq_sqrt hv.le]; ring
  have hmh : M*h≤d*8 := by
    rw [hid]
    apply mul_le_mul_of_nonneg_left _ hd
    exact (mul_le_mul h₁ h₂ (by positivity) (by norm_num)).trans_eq (by norm_num)
  rw [endpoint,abs_sub_comm]
  change M*(3/(1+d)) ≤ 24*(if h ≤ 1 then W else 1/h)
  rw [← mul_div_assoc]
  have hmw : M ≤ W := hw
  split
  · apply (div_le_iff₀ (by positivity)).mpr
    nlinarith only [hmw,hM,mul_nonneg (hM.trans hmw) hd]
  · rename_i he
    have hp := lt_trans zero_lt_one (lt_of_not_ge he)
    rw [mul_one_div]
    apply (div_le_div_iff₀ (by positivity) hp).mpr
    linarith only [hmh]

private theorem saddle_mode {a b r v W : ℝ} (ha : 0<a) (har : a≤r)
    (hrb : r≤b) (hba : b≤3*a) (hv : 0<v) (hw : Real.sqrt r*(Real.sqrt v)⁻¹ ≤ W) :
    ‖(∫ t in a..b,e ((v*r^2)/t+v*t)) - reciprocalSaddleTerm (v*r^2) v‖ ≤
      1/(Real.pi*v) + 24*(endpoint W (v*r^2/a^2-v)+endpoint W (v*r^2/b^2-v)) := by
  have hr := ha.trans_le har
  have hb := hr.trans_le hrb
  have hL : reciprocalSaddleCoordinate r a≤0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr har) (Real.sqrt_nonneg _)
  have hR : 0≤reciprocalSaddleCoordinate r b := div_nonneg (sub_nonneg.mpr hrb) (Real.sqrt_nonneg _)
  have H := reciprocal_stationary_phase ha har hrb hv
  have L := saddle_endpoint_error hr hv ha (hrb.trans hba) hw
  have R := saddle_endpoint_error hr hv hb (by linarith) hw
  rw [abs_of_nonpos hL,mul_neg,←sub_eq_add_neg] at L
  rw [abs_of_nonneg hR] at R
  rw [saddle_term_normalization hr hv,show (fun t : ℝ => e ((v*r^2)/t+v*t))=(fun t : ℝ => e (v*(t+r^2/t))) by funext t; congr 1; ring]
  apply H.trans
  rw [mul_add (Real.sqrt r*(Real.sqrt v)⁻¹),mul_add 24]
  exact add_le_add le_rfl (add_le_add L R)

theorem reciprocal_mode {a b A W : ℝ} (ha : 0<a) (hab : a≤b) (hba : b≤3*a)
    (hA : 0<A) (hw : 1 ≤ W) (hg : Real.sqrt (b^3/A) ≤ W) (q : ℤ) :
    ‖(∫ t in a..b,e (A/t+(q:ℝ)*t)) -
      (if A/b^2≤q ∧ (q:ℝ)≤A/a^2 then reciprocalSaddleTerm A q else 0)‖ ≤
      25*(endpoint W (A/a^2-q)+endpoint W (A/b^2-q)) := by
  let v := (q:ℝ)
  have hb := ha.trans_le hab
  have nn (d : ℝ) : 0 ≤ endpoint W d := by
    unfold endpoint
    split
    · linarith only [hw]
    · positivity
  let G := Real.sqrt (b^3/A)
  split_ifs with H
  · change A/b^2 ≤ v ∧ v ≤ A/a^2 at H
    have hv := lt_of_lt_of_le (by positivity : 0<A/b^2) H.1
    let r := Real.sqrt (A/v)
    have hr : 0<r := Real.sqrt_pos.mpr (by positivity)
    have hsq : r^2=A/v := Real.sq_sqrt (by positivity)
    have hA' : v*r^2=A := by rw [hsq]; field_simp
    have har : a≤r := by
      have hh := (le_div_iff₀ (by positivity : 0<a^2)).mp H.2
      by_contra! hlt
      have hh' : r^2<a^2 := by gcongr
      nlinarith only [mul_lt_mul_of_pos_left hh' hv,hA',hh]
    have hrb : r≤b := by
      have hh := (div_le_iff₀ (by positivity : 0<b^2)).mp H.1
      by_contra! hlt
      have hh' : b^2<r^2 := by gcongr
      nlinarith only [mul_lt_mul_of_pos_left hh' hv,hA',hh]
    have hmr : Real.sqrt r*(Real.sqrt v)⁻¹ ≤ G := by
      rw [←div_eq_mul_inv,←Real.sqrt_div hr.le]
      apply Real.sqrt_le_sqrt
      apply (div_le_div_iff₀ hv hA).mpr
      rw [←hA']; nlinarith only [mul_le_mul_of_nonneg_left (show r^3≤b^3 by gcongr) hv.le]
    have h := saddle_mode ha har hrb hba hv (hmr.trans hg)
    rw [hA'] at h
    have one : 1 ≤ v := by
      have hn : 0 < q := by exact_mod_cast (show (0:ℝ) < q from hv)
      unfold v
      exact_mod_cast (show (1:ℤ) ≤ q by omega)
    have pv : v ≤ Real.pi*v := le_mul_of_one_le_left hv.le (by linarith [Real.pi_gt_three])
    have hc : 1/(Real.pi*v) ≤ endpoint W (A/b^2-v) := by
      rw [endpoint]
      split
      · exact (one_div_le_one_div_of_le zero_lt_one (one.trans pv)).trans (by simpa using hw)
      · rename_i hx
        apply one_div_le_one_div_of_le (lt_trans zero_lt_one (lt_of_not_ge hx))
        rw [abs_of_nonpos (sub_nonpos.mpr H.1)]
        linarith only [pv,show 0 < A/b^2 by positivity]
    apply h.trans
    change _ ≤ 25*(endpoint W (A/a^2-v)+endpoint W (A/b^2-v))
    linarith only [hc,nn (A/a^2-v)]
  · rw [sub_zero]
    exact (outside_slope ha hab hA hw hg H).trans
      (mul_le_mul_of_nonneg_right (by norm_num) (add_nonneg (nn _) (nn _)))

end GaussCircle.Dual.Poisson
