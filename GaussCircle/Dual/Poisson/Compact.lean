/-
Copyright 2026 AnalyticNumberTheory-Lean contributors
Licensed under the Apache License, Version 2.0 (see ../../Recovery/LICENSE).
Adapted from lixiang90/AnalyticNumberTheory-Lean, revision 1214d41,
AnalyticTools/Summation/{EndpointFourier,Poisson}.lean.
Modified for Lean 4.35 with local imports and namespace. Specialized the compact support case to zero.
See PROVENANCE.md for details.
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Fourier.PoissonSummation

/-! # Poisson summation at zero for a compactly supported C¹ function -/

noncomputable section
namespace GaussCircle.Dual.Poisson

open MeasureTheory Set Filter
open scoped Topology FourierTransform

open Real Complex AddCircle in
/-- A continuously differentiable function on [0,1] with matching endpoint values
has absolutely summable Fourier coefficients. -/
private theorem summable_fourierCoeffOn_of_equal_endpoints {F F' : ℝ → ℂ}
    (hF10 : F 1 = F 0) (hF_deriv : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (F' x) x)
    (hF'_cont : ContinuousOn F' (Set.Icc (0 : ℝ) 1)) :
    Summable (fourierCoeffOn zero_lt_one F) := by
  have hF'_int : IntervalIntegrable F' volume 0 1 := hF'_cont.intervalIntegrable_of_Icc zero_le_one
  have hsq_inv : Summable fun n : ℤ => ((n : ℝ) ^ 2)⁻¹ := by
    rw [summable_int_iff_summable_nat_and_neg]
    constructor <;> simp [Real.summable_nat_pow_inv.mpr one_lt_two]
  have hF'_L2 : MemLp F' 2 (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
    have : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
      refine ⟨?_⟩
      rw [Measure.restrict_apply_univ, Real.volume_Ioc]
      exact ENNReal.ofReal_lt_top
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hF'_cont
    have hmeas : AEStronglyMeasurable F' (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
      (hF'_cont.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    exact MemLp.of_bound hmeas C
      ((ae_restrict_mem measurableSet_Ioc).mono fun z hz => hC z (Set.Ioc_subset_Icc_self hz))
  have hparseval : Summable fun n : ℤ => ‖fourierCoeffOn zero_lt_one F' n‖ ^ 2 :=
    (hasSum_sq_fourierCoeffOn zero_lt_one hF'_L2).summable
  have h_sum_norm : Summable fun n : ℤ => ‖fourierCoeffOn zero_lt_one F n‖ := by
    have hzero : Summable fun n : ℤ => if n = 0 then ‖fourierCoeffOn zero_lt_one F 0‖ else 0 :=
      summable_of_ne_finset_zero (s := ({0} : Finset ℤ)) fun n hn => by
        simp only [Finset.mem_singleton] at hn
        simp [hn]
    have hdom : Summable fun n : ℤ =>
        (4 * Real.pi)⁻¹ * (((n : ℝ) ^ 2)⁻¹ + ‖fourierCoeffOn zero_lt_one F' n‖ ^ 2) +
          if n = 0 then ‖fourierCoeffOn zero_lt_one F 0‖ else 0 :=
      ((hsq_inv.add hparseval).mul_left _).add hzero
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hdom
    by_cases hn : n = 0
    · subst hn
      have hpos1 : 0 ≤ (4 * Real.pi)⁻¹ * ((((0 : ℤ) : ℝ) ^ 2)⁻¹ +
          ‖fourierCoeffOn zero_lt_one F' 0‖ ^ 2) := by positivity
      have hif : (if (0 : ℤ) = 0 then ‖fourierCoeffOn zero_lt_one F 0‖ else 0) = ‖fourierCoeffOn zero_lt_one F 0‖ := rfl
      rw [hif]
      exact le_add_of_nonneg_left hpos1
    · have hibp := fourierCoeffOn_of_hasDerivAt zero_lt_one hn hF_deriv hF'_int
      simp only [hF10, sub_self, mul_zero, zero_sub, Complex.ofReal_one, Complex.ofReal_zero,
        sub_zero, one_mul] at hibp
      rw [hibp, norm_mul, norm_neg]
      have hdenom : ‖(1 : ℂ) / (-2 * Real.pi * Complex.I * n)‖ =
          (2 * Real.pi * |(n : ℝ)|)⁻¹ := by
        rw [one_div, norm_inv, norm_mul, norm_mul, norm_mul, norm_neg,
          Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos Real.pi_pos, Complex.norm_I, mul_one, Complex.norm_intCast]
      rw [hdenom]
      have hpi : 0 < 2 * Real.pi := by positivity
      have ham : |(n : ℝ)|⁻¹ * ‖fourierCoeffOn zero_lt_one F' n‖ ≤
          2⁻¹ * (((n : ℝ) ^ 2)⁻¹ + ‖fourierCoeffOn zero_lt_one F' n‖ ^ 2) := by
        have hsq : 0 ≤ (|(n : ℝ)|⁻¹ - ‖fourierCoeffOn zero_lt_one F' n‖) ^ 2 := sq_nonneg _
        have hsq_id : (|(n : ℝ)|⁻¹) ^ 2 = ((n : ℝ) ^ 2)⁻¹ := by rw [inv_pow, sq_abs]
        nlinarith [hsq, hsq_id]
      calc (2 * Real.pi * |(n : ℝ)|)⁻¹ * ‖fourierCoeffOn zero_lt_one F' n‖
          = (2 * Real.pi)⁻¹ * (|(n : ℝ)|⁻¹ * ‖fourierCoeffOn zero_lt_one F' n‖) := by
              rw [mul_inv]; ring
        _ ≤ (2 * Real.pi)⁻¹ * (2⁻¹ * (((n : ℝ) ^ 2)⁻¹ + ‖fourierCoeffOn zero_lt_one F' n‖ ^ 2)) :=
              mul_le_mul_of_nonneg_left ham (inv_nonneg.mpr hpi.le)
        _ = (4 * Real.pi)⁻¹ * (((n : ℝ) ^ 2)⁻¹ + ‖fourierCoeffOn zero_lt_one F' n‖ ^ 2) +
              if n = 0 then ‖fourierCoeffOn zero_lt_one F 0‖ else 0 := by
              simp only [hn, ite_false, add_zero]
              ring
  exact h_sum_norm.of_norm

private lemma compactSupport_bound {E : Type*} [Zero E] {f : ℝ → E}
    (hf : HasCompactSupport f) : ∃ R : ℝ, 0 ≤ R ∧ ∀ x : ℝ, R < |x| → f x = 0 := by
  obtain ⟨R, hR⟩ := hf.isCompact.isBounded.subset_closedBall 0
  refine ⟨max R 0, le_max_right _ _, fun x hx => ?_⟩
  by_contra hne
  have hmem : x ∈ tsupport f := subset_tsupport f (Function.mem_support.mpr hne)
  have hle : |x| ≤ R := by simpa [Metric.mem_closedBall, Real.dist_eq] using hR hmem
  exact absurd hx (not_lt.mpr (hle.trans (le_max_left _ _)))

private lemma compactSupport_deriv_eq_zero_of_bound {f f' : ℝ → ℂ} {R : ℝ}
    (hR : ∀ x : ℝ, R < |x| → f x = 0) (hf : ∀ x : ℝ, HasDerivAt f (f' x) x)
    {y : ℝ} (hy : R < |y|) : f' y = 0 := by
  have hopen : IsOpen {z : ℝ | R < |z|} := isOpen_lt continuous_const continuous_abs
  have hev : f =ᶠ[𝓝 y] fun _ => (0 : ℂ) :=
    Filter.eventuallyEq_of_mem (hopen.mem_nhds hy) fun z hz => hR z hz
  have h0 : HasDerivAt f 0 y := (hasDerivAt_const y (0 : ℂ)).congr_of_eventuallyEq hev
  exact (hf y).unique h0

private lemma compactSupport_locally_summable_norm {f : C(ℝ, ℂ)} (hf : HasCompactSupport f)
    (K : TopologicalSpace.Compacts ℝ) :
    Summable fun n : ℤ => ‖(f.comp <| ContinuousMap.addRight n).restrict K‖ := by
  obtain ⟨R, hR0, hR⟩ := compactSupport_bound hf
  obtain ⟨M, hM⟩ := K.isCompact.isBounded.subset_closedBall 0
  let M' : ℝ := max M 0
  let N : ℤ := ⌈M' + R⌉
  refine summable_of_ne_finset_zero (s := Finset.Icc (-N) N) fun n hn => ?_
  have hn_gt : M' + R < |(n : ℝ)| := by
    simp only [Finset.mem_Icc, not_and, not_le] at hn
    by_cases hneg : n < -N
    · have h1 : (⌈M' + R⌉ : ℝ) < -(n : ℝ) := by
        have hlt : N < -n := by omega
        exact_mod_cast hlt
      have h2 : M' + R < -(n : ℝ) := (Int.le_ceil (M' + R)).trans_lt h1
      exact h2.trans_le (neg_le_abs _)
    · have hlt : N < n := hn (not_lt.mp hneg)
      have h1 : (⌈M' + R⌉ : ℝ) < (n : ℝ) := by exact_mod_cast hlt
      have h2 : M' + R < (n : ℝ) := (Int.le_ceil (M' + R)).trans_lt h1
      exact h2.trans_le (le_abs_self _)
  have hzero : (f.comp <| ContinuousMap.addRight n).restrict K = 0 := by
    ext x
    have hxM : |(x : ℝ)| ≤ M' := by
      have hmem : (x : ℝ) ∈ Metric.closedBall (0 : ℝ) M := hM x.2
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hmem
      exact hmem.trans (le_max_left _ _)
    have hxn : R < |(x : ℝ) + n| := by
      have htri : |(n : ℝ)| ≤ |(x : ℝ) + n| + |(x : ℝ)| := by
        calc |(n : ℝ)| = |((x : ℝ) + n) - x| := by ring_nf
          _ ≤ |(x : ℝ) + n| + |(x : ℝ)| := abs_sub _ _
      linarith
    exact hR ((x : ℝ) + n) hxn
  rw [hzero, norm_zero]

/-- Poisson summation at zero for a compactly supported C¹ function. -/
private theorem poisson_summation_compactSupport_c1 {f f' : ℝ → ℂ} (hf_supp : HasCompactSupport f)
    (hf_deriv : ∀ x : ℝ, HasDerivAt f (f' x) x) (hf'_cont : Continuous f') :
    ∑' n : ℤ, f n = ∑' n : ℤ, 𝓕 f n := by
  let f_cmap : C(ℝ, ℂ) := ⟨f, continuous_iff_continuousAt.mpr fun z => (hf_deriv z).continuousAt⟩
  have h_norm : ∀ K : TopologicalSpace.Compacts ℝ,
      Summable fun n : ℤ => ‖(f_cmap.comp <| ContinuousMap.addRight n).restrict K‖ :=
    compactSupport_locally_summable_norm hf_supp
  obtain ⟨R, hR0, hR⟩ := compactSupport_bound hf_supp
  let N : ℤ := ⌈R + 2⌉
  let S : Finset ℤ := Finset.Icc (-N) N
  let F : ℝ → ℂ := fun y => ∑' n : ℤ, f (y + n)
  let F' : ℝ → ℂ := fun y => ∑' n : ℤ, f' (y + n)
  have h_out : ∀ y ∈ Set.Icc (-1 : ℝ) 2, ∀ n : ℤ, n ∉ S →
      f (y + n) = 0 ∧ f' (y + n) = 0 := by
    intro y hy n hn
    have hy_bd : |y| ≤ 2 := by
      rw [abs_le]
      exact ⟨by linarith [hy.1], hy.2⟩
    have hn_gt : R + 2 < |(n : ℝ)| := by
      simp only [S, Finset.mem_Icc, not_and, not_le] at hn
      by_cases hneg : n < -N
      · have h1 : (⌈R + 2⌉ : ℝ) < -(n : ℝ) := by
          have hlt : N < -n := by omega
          exact_mod_cast hlt
        exact ((Int.le_ceil (R + 2)).trans_lt h1).trans_le (neg_le_abs _)
      · have hlt : N < n := hn (not_lt.mp hneg)
        have h1 : (⌈R + 2⌉ : ℝ) < (n : ℝ) := by exact_mod_cast hlt
        exact ((Int.le_ceil (R + 2)).trans_lt h1).trans_le (le_abs_self _)
    have hyn : R < |y + n| := by
      have htri : |(n : ℝ)| ≤ |y + n| + |y| := by
        calc |(n : ℝ)| = |(y + n) - y| := by ring_nf
          _ ≤ |y + n| + |y| := abs_sub _ _
      linarith
    exact ⟨hR (y + n) hyn, compactSupport_deriv_eq_zero_of_bound hR hf_deriv hyn⟩
  have hF_eq : ∀ y ∈ Set.Icc (-1 : ℝ) 2, F y = ∑ n ∈ S, f (y + n) := by
    intro y hy
    exact tsum_eq_sum fun n hn => (h_out y hy n hn).1
  have hF'_eq : ∀ y ∈ Set.Icc (-1 : ℝ) 2, F' y = ∑ n ∈ S, f' (y + n) := by
    intro y hy
    exact tsum_eq_sum fun n hn => (h_out y hy n hn).2
  have hF_deriv : ∀ y ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (F' y) y := by
    intro y hy
    rw [Set.uIcc_of_le zero_le_one] at hy
    have hy_ioo : y ∈ Set.Ioo (-1 : ℝ) 2 := ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hsum_deriv : HasDerivAt (fun z : ℝ => ∑ n ∈ S, f (z + n)) (∑ n ∈ S, f' (y + n)) y := by
      refine HasDerivAt.fun_sum fun n _ => ?_
      have hd := hf_deriv (y + n)
      have hadd : HasDerivAt (fun z : ℝ => z + (n : ℝ)) 1 y := (hasDerivAt_id' y).add_const (n : ℝ)
      have hc := hd.scomp y hadd
      simpa only [Function.comp_def, one_smul] using hc
    have hev : F =ᶠ[𝓝 y] fun z : ℝ => ∑ n ∈ S, f (z + n) :=
      Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hy_ioo) fun z hz =>
        hF_eq z (Set.Ioo_subset_Icc_self hz)
    rw [hF'_eq y ⟨by linarith [hy.1], by linarith [hy.2]⟩]
    exact hsum_deriv.congr_of_eventuallyEq hev
  have hF'_cont : ContinuousOn F' (Set.Icc (0 : ℝ) 1) := by
    have hsum_cont : Continuous fun z : ℝ => ∑ n ∈ S, f' (z + n) := by
      induction S using Finset.induction with
      | empty => simpa using continuous_const
      | @insert m s hms ih =>
        simp_rw [Finset.sum_insert hms]
        exact (hf'_cont.comp (continuous_id.add continuous_const)).add ih
    exact hsum_cont.continuousOn.congr fun z hz =>
      hF'_eq z ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hF10 : F 1 = F 0 := by
    have hshift : (∑' n : ℤ, f (1 + (n : ℝ))) = ∑' n : ℤ, f (0 + ((n + 1 : ℤ) : ℝ)) := by
      refine tsum_congr fun n => ?_
      push_cast
      ring_nf
    simp only [F]
    rw [hshift]
    exact (Equiv.addRight (1 : ℤ)).tsum_eq fun m : ℤ => f (0 + (m : ℝ))
  have hcoeff_eq : ∀ n : ℤ, fourierCoeffOn zero_lt_one F n = 𝓕 f n := by
    intro n
    have h1 : fourierCoeff (Function.Periodic.lift <| f_cmap.periodic_tsum_comp_add_zsmul 1) n =
        𝓕 f n := Real.fourierCoeff_tsum_comp_add h_norm n
    rw [← h1, fourierCoeffOn_eq_integral, fourierCoeff_eq_intervalIntegral _ n 0, zero_add]
    simp_rw [smul_eq_mul, fourier_coe_apply]
    simp only [sub_zero, div_one, Complex.ofReal_one]
    congr 1
    refine intervalIntegral.integral_congr fun z _ => ?_
    have hz_val : (Function.Periodic.lift <| f_cmap.periodic_tsum_comp_add_zsmul 1)
        (z : UnitAddCircle) = F z := by
      rw [Function.Periodic.lift_coe]
      simp only [zsmul_one]
      rw [← ContinuousMap.tsum_apply (ContinuousMap.summable_of_locally_summable_norm h_norm)]
      rfl
    rw [hz_val]
  have h_sum : Summable fun n : ℤ => 𝓕 (f_cmap : ℝ → ℂ) n :=
    (summable_fourierCoeffOn_of_equal_endpoints hF10 hF_deriv hF'_cont).congr hcoeff_eq
  simpa [f_cmap] using Real.tsum_eq_tsum_fourier h_norm h_sum 0

/-- **Truncated Poisson summation formula at `x = 0`** for a `C^1` function supported inside
`[a, b]` (`a ≤ b`):
`∑ n ∈ Finset.Icc ⌈a⌉ ⌊b⌋, f n = ∑' n : ℤ, ∫ t in a..b, cexp ((-2 * π * t * n : ℝ) * I) * f t`. -/
public theorem poisson_summation_compactSupport_truncated_zero {a b : ℝ} (hab : a ≤ b) {f f' : ℝ → ℂ}
    (hf_supp : ∀ t ∉ Set.Icc a b, f t = 0) (hf_deriv : ∀ x : ℝ, HasDerivAt f (f' x) x)
    (hf'_cont : Continuous f') :
    ∑ n ∈ Finset.Icc ⌈a⌉ ⌊b⌋, f n =
      ∑' n : ℤ, ∫ t in a..b, Complex.exp ((-2 * Real.pi * t * n : ℝ) * Complex.I) * f t := by
  have hcs : HasCompactSupport f :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc fun t ht => by
      by_contra hnot
      exact ht (hf_supp t hnot)
  have hps := poisson_summation_compactSupport_c1 hcs hf_deriv hf'_cont
  have hlhs : ∑' n : ℤ, f n = ∑ n ∈ Finset.Icc ⌈a⌉ ⌊b⌋, f n := by
    refine tsum_eq_sum fun n hn => ?_
    refine hf_supp n fun hmem => hn ?_
    simp only [Finset.mem_Icc]
    exact ⟨Int.ceil_le.mpr hmem.1, Int.le_floor.mpr hmem.2⟩
  have hrhs : ∀ n : ℤ,
      𝓕 f n = ∫ t in a..b, Complex.exp ((-2 * Real.pi * t * n : ℝ) * Complex.I) * f t := by
    intro n
    rw [Real.fourier_real_eq_integral_exp_smul]
    simp_rw [smul_eq_mul]
    have hint_eq :
        ∫ v : ℝ, Complex.exp ((-2 * Real.pi * v * (n : ℝ) : ℝ) * Complex.I) * f v =
          ∫ v in Set.Icc a b,
            Complex.exp ((-2 * Real.pi * v * (n : ℝ) : ℝ) * Complex.I) * f v := by
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun v hv => ?_).symm
      rw [hf_supp v hv, mul_zero]
    rw [hint_eq, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  rw [← hlhs]
  simpa only [hrhs] using hps

end GaussCircle.Dual.Poisson
