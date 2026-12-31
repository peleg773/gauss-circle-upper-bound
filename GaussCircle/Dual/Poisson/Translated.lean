/-
Copyright 2026 AnalyticNumberTheory-Lean contributors
Licensed under the Apache License, Version 2.0 (see ../../Recovery/LICENSE).
Adapted from lixiang90/AnalyticNumberTheory-Lean, revision 1214d41,
ExponentialSums/ReciprocalBProcess.lean.
Modified for Lean 4.35 with local imports, namespace and GaussCircle.e.
Extended the Poisson step to a real shift and a general upper bound on the
slope magnitude. Negated the frequencies and translated the dual integrals.
See PROVENANCE.md for details.
-/
module

public import GaussCircle.Dual.Poisson.Sharp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! # Sharp Poisson summation for a translated reciprocal phase -/

@[expose] public noncomputable section
namespace GaussCircle.Dual.Poisson
open Set

private theorem translate_dual_sum (a b A w U : ℝ) :
    (∑ n ∈ Finset.Icc (⌊-U⌋ - 1) (1 : ℤ),
      ∫ t in a..b, e (A / (t + w) - (n : ℝ) * t)) =
    ∑ q ∈ Finset.Icc (-1 : ℤ) (⌈U⌉ + 1),
      e (-w * q) * (∫ t in (a + w)..(b + w), e (A / t + (q : ℝ) * t)) := by
  apply Finset.sum_equiv (Equiv.neg ℤ)
  · intro n
    simp only [Finset.mem_Icc, Int.floor_neg, Equiv.neg_apply]
    omega
  · intro n _
    rw [Equiv.neg_apply, Int.cast_neg, ← intervalIntegral.integral_comp_add_right,
      ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only
    rw [← VanDerCorput.e_add]
    congr 1
    ring

/-- Truncated Poisson formula for a reciprocal phase on the lattice shifted by
`w`. The bound `U` may exceed the maximum slope magnitude at the left endpoint. -/
theorem translated {a b : ℤ} {A w U : ℝ} (hab : a < b) (ha : 0 < (a : ℝ) + w)
    (hA : 0 < A) (hU : A / ((a : ℝ) + w)^2 ≤ U) :
    ‖(∑ n ∈ Finset.Ioc a b, e (A / ((n : ℝ) + w))) -
      ∑ q ∈ Finset.Icc (-1 : ℤ) (⌈U⌉ + 1),
        e (-w * q) * (∫ t in ((a : ℝ) + w)..((b : ℝ) + w), e (A / t + (q : ℝ) * t))‖ ≤
      64 * (1 + Real.log (2 + U)) := by
  let S := Icc ((a : ℝ) + 1/4) ((b : ℝ) + 3/4)
  have lower {t : ℝ} (ht : t ∈ S) : (a : ℝ) + w ≤ t + w :=
    add_le_add_left (le_trans (le_add_of_nonneg_right (by norm_num)) ht.1) w
  have pos {t : ℝ} (ht : t ∈ S) : 0 < t + w := ha.trans_le (lower ht)
  have hc : ContinuousOn (fun t : ℝ => A / (t + w)) (Icc (a : ℝ) ((b : ℝ) + 3/4)) :=
    continuousOn_const.div (continuousOn_id.add continuousOn_const)
      (fun _ ht => (ha.trans_le (add_le_add_left ht.1 w)).ne')
  have hd (t : ℝ) (ht : t ∈ S) :
      HasDerivAt (fun t : ℝ => A / (t + w)) (-A / (t + w)^2) t := by
    simpa only [zero_mul, mul_one, zero_sub] using
      (hasDerivAt_const t A).fun_div ((hasDerivAt_id' t).add_const w) (pos ht).ne'
  have hd' (t : ℝ) (ht : t ∈ S) :
      HasDerivAt (fun t : ℝ => -A / (t + w)^2) (2 * A / (t + w)^3) t := by
    apply ((hasDerivAt_const t (-A)).fun_div (((hasDerivAt_id' t).add_const w).fun_pow 2)
      (pow_ne_zero _ (pos ht).ne')).congr_deriv
    field_simp [(pos ht).ne']
    ring
  have hc' : ContinuousOn (fun t : ℝ => 2 * A / (t + w)^3) S :=
    continuousOn_const.div ((continuousOn_id.add continuousOn_const).pow 3)
      (fun _ ht => pow_ne_zero _ (pos ht).ne')
  have hbound (t : ℝ) (ht : t ∈ S) : -U ≤ -A / (t + w)^2 ∧ -A / (t + w)^2 ≤ 0 := by
    rw [neg_div, neg_le_neg_iff, neg_nonpos]
    exact ⟨(div_le_div_of_nonneg_left hA.le (by positivity)
      (pow_le_pow_left₀ ha.le (lower ht) 2)).trans hU, by positivity⟩
  have hp := vanDerCorput_poisson_sharp (α := -U) (β := 0) hab
    (neg_nonpos.mpr (le_trans (by positivity) hU)) hc hd hd' hc'
    (Or.inl (fun t ht => by have := pos ht; positivity)) hbound
  rw [← translate_dual_sum]
  simpa only [Int.ceil_zero, zero_add, zero_sub, neg_neg] using hp

end GaussCircle.Dual.Poisson
