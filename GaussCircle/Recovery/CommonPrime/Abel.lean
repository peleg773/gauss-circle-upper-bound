/-
Adapted from Marcin Bartosiak's gauss-circle-23-74 (Apache-2.0).
Modified for this project (module paths and Lean version). See PROVENANCE.md.
-/
module

public import GaussCircle.Recovery.CommonPrime.Geometric
public import Mathlib.Algebra.BigOperators.Module

set_option maxHeartbeats 2000000
@[expose] public section
noncomputable section
namespace CommonPrime
namespace PrimeSum
open Finset

/-- Abel summation on a fixed prefix, retaining the exact total variation
needed for log weights and for their reciprocals. -/
theorem abel_bound (f : ℕ → ℝ) (g : ℕ → ℂ) (N : ℕ) {A : ℝ} (_hA : 0 ≤ A)
    (h : ∀ k ≤ N, ‖∑ i ∈ range k, g i‖ ≤ A) :
    ‖∑ i ∈ range N, f i • g i‖ ≤
      (|f (N-1)| + ∑ i ∈ range (N-1), |f (i+1)-f i|)*A := by
  rw [sum_range_by_parts]
  apply (norm_sub_le ..).trans
  rw [norm_smul,Real.norm_eq_abs,add_mul,sum_mul]
  apply add_le_add (mul_le_mul_of_nonneg_left (h N le_rfl) (abs_nonneg _))
  apply (norm_sum_le ..).trans
  apply sum_le_sum; intro i hi
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (h (i+1) (by have := mem_range.mp hi; omega)) (abs_nonneg _)

/-- Decreasing nonnegative weights, used to remove the von Mangoldt log. -/
theorem abel_antitone (f : ℕ → ℝ) (g : ℕ → ℂ) (N : ℕ) (hf : Antitone f) (h₀ : ∀ i, 0 ≤ f i)
    {A : ℝ} (hA : 0 ≤ A) (h : ∀ k ≤ N, ‖∑ i ∈ range k, g i‖ ≤ A) :
    ‖∑ i ∈ range N, f i • g i‖ ≤ f 0*A := by
  apply (abel_bound f g N hA h).trans_eq
  simp_rw [abs_of_nonpos (sub_nonpos.mpr (hf (Nat.le_succ _)))]
  rw [sum_neg_distrib,sum_range_sub f,abs_of_nonneg (h₀ _)]; ring

end PrimeSum
end CommonPrime
