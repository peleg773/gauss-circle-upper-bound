module

public import GaussCircle.CubicSieveBox
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

@[expose] public noncomputable section
namespace GaussCircle.Cubic.Smoothing
open Finset

/-- Normalize the endpoint and the prefix average by their total weight. -/
private theorem abel_jensen {J : ℕ} (hJ : 0 < J) {q : ℝ} (hq : 1 ≤ q)
    {x : ℝ} (hx : 0 ≤ x) (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (x + 100 / (J : ℝ) * ∑ i ∈ range J, f i) ^ q ≤
      (101 : ℝ) ^ q * (x ^ q + (1 / (J : ℝ)) * ∑ i ∈ range J, f i ^ q) := by
  have h := (convexOn_rpow hq).map_add_sum_le (t := range J)
    (v := 1 / 101) (w := fun _ => 100 / 101 * (1 / (J : ℝ))) (q := x) (p := f)
    (fun _ _ => by positivity)
    (by
      rw [sum_const, card_range, nsmul_eq_mul]
      field_simp
      ring)
    (fun i _ => hf i) (by norm_num) hx
  simp only [smul_eq_mul, ← mul_sum] at h
  have hs := sum_nonneg (s := range J) (fun i _ => hf i)
  rw [show x + 100 / (J : ℝ) * ∑ i ∈ range J, f i =
      101 * (1 / 101 * x + 100 / 101 * (1 / (J : ℝ)) * ∑ i ∈ range J, f i) by ring,
    Real.mul_rpow (by norm_num) (by positivity)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine h.trans (add_le_add (mul_le_of_le_one_left (by positivity) (by norm_num)) ?_)
  rw [mul_assoc]
  exact mul_le_of_le_one_left (mul_nonneg (by positivity)
    (sum_nonneg fun i _ => Real.rpow_nonneg (hf i) _)) (by norm_num)

/-- Abel summation with bounded weights varying by at most 100/J per step. -/
theorem abel_pow {J j : ℕ} (hj : j ≤ J) (hJ : 0 < J) {q : ℝ} (hq : 1 ≤ q)
    (w z : ℕ → ℂ) (hw : ∀ k < J, ‖w k‖ ≤ 1)
    (hd : ∀ k, k+1 < J → ‖w k - w (k+1)‖ ≤ 100/(J:ℝ)) :
    ‖∑ k ∈ range j, w k * z k‖^q ≤ (101:ℝ)^q * (‖∑ k ∈ range j, z k‖^q +
      (1/(J:ℝ)) * ∑ i ∈ range J, ‖∑ k ∈ range (i+1), z k‖^q) := by
  refine le_trans ?_ (abel_jensen hJ hq (norm_nonneg (∑ k ∈ range j, z k))
    (fun i => ‖∑ k ∈ range (i+1), z k‖) (fun _ => norm_nonneg _))
  apply Real.rpow_le_rpow (norm_nonneg _) _ (by positivity)
  change ‖∑ k ∈ range j, w k • z k‖ ≤ _
  rw [sum_range_by_parts]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hw _ (by omega))
  · have sub : range (j-1) ⊆ range J := range_mono (by omega)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => norm_nonneg _)) (by positivity))
    rw [mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
    rw [norm_smul, norm_sub_rev]
    have := mem_range.mp hi
    exact mul_le_mul_of_nonneg_right (hd i (by omega)) (norm_nonneg _)

end GaussCircle.Cubic.Smoothing
