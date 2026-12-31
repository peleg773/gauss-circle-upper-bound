module

public import GaussCircle.Dual.IntegerSpacing
public import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas

/-! Integer labels at the critical resolution for the reciprocal eighth root.
For positive n the label is the largest k such that n k⁸ ≤ N¹⁷.
The equality test itself involves only arithmetic on natural numbers. -/
set_option maxHeartbeats 1200000
@[expose] public section
namespace GaussCircle.Dual.Pair.Eighth
open Finset Real

def label (N n : ℕ) := Nat.nthRoot 8 (N^17 / n)
def interval (N : ℕ) := Ioc (N/2) N
def pairLabel (N : ℕ) (p : ℕ × ℕ) := label N p.1 + label N p.2
def pairs (N : ℕ) := interval N ×ˢ interval N

def energy (N : ℕ) := ((pairs N ×ˢ pairs N).filter fun w =>
    pairLabel N w.1 = pairLabel N w.2).card

theorem le_label {N n k : ℕ} (np : 0 < n) : k ≤ label N n ↔ k^8*n ≤ N^17 := by
  rw [label,Nat.le_nthRoot_iff (by decide),Nat.le_div_iff_mul_le np]

noncomputable section

variable {N n : ℕ} {A : ℝ}

def resolution (N : ℕ) := (N:ℝ)^2*(N:ℝ)^(1/8:ℝ)
def value (n : ℕ) := (n:ℝ)^(-(1/8):ℝ)
def pairValue (p : ℕ × ℕ) := value p.1 + value p.2

theorem floor_label (N : ℕ) (np : 0 < n) : label N n = ⌊resolution N * value n⌋₊ := by
  have np' : 0 < (n:ℝ) := by positivity
  have eq : (resolution N * value n)^8 = (N:ℝ)^17/n := by
    unfold resolution value
    rw [mul_pow,mul_pow,← Real.rpow_mul_natCast (Nat.cast_nonneg N),
      ← Real.rpow_mul_natCast np'.le,show -(1/8:ℝ)*(↑(8:ℕ):ℝ) = -1 by norm_num,
      Real.rpow_neg_one]
    norm_num
    ring
  have hn : 0 ≤ resolution N * value n := by unfold resolution value; positivity
  apply eq_of_forall_le_iff
  intro k
  rw [le_label np, Nat.le_floor_iff hn,
    ← pow_le_pow_iff_left₀ (Nat.cast_nonneg k) hn (by decide : (8:ℕ) ≠ 0),eq,le_div_iff₀ np']
  norm_cast

theorem pair_round {p : ℕ × ℕ} (hp : p ∈ pairs N) :
    (pairLabel N p:ℝ) ≤ resolution N * pairValue p ∧
      resolution N * pairValue p < (pairLabel N p:ℝ) + 2 := by
  have f {n : ℕ} (h : n ∈ interval N) :
      (label N n:ℝ) ≤ resolution N * value n ∧
        resolution N * value n < (label N n:ℝ) + 1 := by
    rw [floor_label N (lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp h).1)]
    exact ⟨Nat.floor_le (by unfold resolution value; positivity),Nat.lt_floor_add_one _⟩
  obtain ⟨a,b⟩ := f (mem_product.mp hp).1
  obtain ⟨c,d⟩ := f (mem_product.mp hp).2
  rw [pairLabel,Nat.cast_add,pairValue,mul_add]
  exact ⟨add_le_add a c,by linarith only [b,d]⟩

theorem interval_eq (A : ℝ) (ha : 2 ≤ A) : interval ⌊2*A⌋₊ = Ioc ⌊A⌋₊ ⌊2*A⌋₊ := by
  have eq : ⌊2*A⌋₊ / 2 = ⌊A⌋₊ := by
    apply eq_of_forall_le_iff
    intro n
    rw [Nat.le_div_iff_mul_le (by norm_num),Nat.le_floor_iff (by linarith),
      Nat.le_floor_iff (by linarith)]
    push_cast
    constructor <;> intro h <;> linarith
  rw [interval,eq]

theorem upper (ha : 2 ≤ A) (hi : (N:ℝ) ≤ 2*A) :
    resolution N * A^(-(1/8):ℝ) ≤ 8*A^2 := by
  have ap : 0 < A := by linarith
  have r := Real.rpow_le_rpow (Nat.cast_nonneg _) hi (by norm_num : (0:ℝ) ≤ 1/8)
  rw [Real.mul_rpow (by norm_num) ap.le] at r
  have m := Real.rpow_le_self_of_one_le (by norm_num : (1:ℝ) ≤ 2) (by norm_num : (1/8:ℝ) ≤ 1)
  unfold resolution
  rw [Real.rpow_neg ap.le]
  calc
    _ ≤ (2*A)^2 * (2*A^(1/8:ℝ)) * (A^(1/8:ℝ))⁻¹ := by
      have u := r.trans (mul_le_mul_of_nonneg_right m (by positivity))
      gcongr
    _ = _ := by field_simp; ring

theorem lower (ha : 2 ≤ A) (lo : A ≤ N) :
    A^2 ≤ resolution N * A^(-(1/8):ℝ) := by
  have ap : 0 < A := by linarith
  unfold resolution
  rw [Real.rpow_neg ap.le,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  gcongr

end
end GaussCircle.Dual.Pair.Eighth
