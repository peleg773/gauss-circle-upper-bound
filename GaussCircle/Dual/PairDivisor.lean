/-
Adapted from Marcin Bartosiak's gauss-circle-23-74 (Apache-2.0).
Modified imports, namespaces and statements. See PairProvenance.md.
-/
module

public import GaussCircle.Dual.Middle
public import Mathlib.NumberTheory.ArithmeticFunction.Misc

set_option maxHeartbeats 1000000
@[expose] public noncomputable section
namespace GaussCircle.Dual.Pair
open Finset


theorem exponent_le_pow (e : ℕ) : e+1 ≤ 2^e := by
  induction e with
  | zero => decide
  | succ e ih => rw [pow_succ]; omega

theorem small_factor (d : ℕ) (hd : 0 < d) (e : ℕ) : (e+1)^d ≤ d^d * 2^e := by
  have h : e+1 ≤ d * 2^(e/d) :=
    (show e+1 ≤ d*(e/d+1) by rw [Nat.mul_add_one]; have := Nat.mod_add_div e d; have := Nat.mod_lt e hd; omega).trans
      (Nat.mul_le_mul_left d (exponent_le_pow _))
  calc
    (e+1)^d ≤ (d*2^(e/d))^d := Nat.pow_le_pow_left h _
    _ = d^d * 2^(e/d*d) := by rw [mul_pow,pow_mul]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self e d))

theorem divisor_power_bound (d : ℕ) (hd : 0 < d) {n : ℕ} (hn : n ≠ 0) :
    n.divisors.card^d ≤ (d^d)^(2^d)*n := by
  let B := range (2^d)
  rw [Nat.card_divisors hn,← prod_pow]
  calc
    _ ≤ ∏ p ∈ n.primeFactors, (if p ∈ B then d^d else 1)*p^(n.factorization p) := by
      apply prod_le_prod; intro p hp
      have hh := (Nat.prime_of_mem_primeFactors hp).two_le
      by_cases hl : p ∈ B
      · simp only [hl,↓reduceIte]
        exact (small_factor d hd _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hh _))
      · simp only [hl,↓reduceIte,one_mul]
        have hle : 2^d ≤ p := le_of_not_gt (fun h ↦ hl (mem_range.mpr h))
        calc
          _ ≤ (2^(n.factorization p))^d := Nat.pow_le_pow_left (exponent_le_pow _) _
          _ = (2^d)^(n.factorization p) := by rw [← pow_mul,Nat.mul_comm,pow_mul]
          _ ≤ _ := Nat.pow_le_pow_left hle _
    _ = (d^d)^(n.primeFactors ∩ B).card*n := by
      rw [prod_mul_distrib,prod_ite_mem,prod_const,← Nat.prod_primeFactors_pow_factorization hn]
    _ ≤ _ := by
      apply Nat.mul_le_mul_right; apply Nat.pow_le_pow_right (pow_pos hd _)
      simpa [B] using (card_le_card (inter_subset_right (s₁ := n.primeFactors) (s₂ := B)))

theorem divisor_subpower {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, n ≠ 0 → (n.divisors.card:ℝ) ≤ C*(n:ℝ)^δ := by
  obtain ⟨d,hd⟩ := exists_nat_gt (1/δ)
  have hd' : 0 < (d:ℝ) := (by positivity : 0 < 1/δ).trans hd
  let c := (d^d)^(2^d)
  refine ⟨(c:ℝ)^(1/(d:ℝ)),by positivity,?_⟩
  intro n hn
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have he : (n.divisors.card:ℝ)^d ≤ (c:ℝ)*n := by
    exact_mod_cast divisor_power_bound d (by exact_mod_cast hd') hn
  have hh := Real.rpow_le_rpow (by positivity) he (by positivity : 0 ≤ 1/(d:ℝ))
  rw [Real.mul_rpow (by positivity) (by positivity),← Real.rpow_natCast_mul (by positivity)] at hh
  rw [mul_one_div_cancel hd'.ne',Real.rpow_one] at hh
  apply hh.trans; gcongr
  exact (div_le_iff₀ hd').mpr (by linarith [(div_lt_iff₀ hδ).mp hd])

end GaussCircle.Dual.Pair
