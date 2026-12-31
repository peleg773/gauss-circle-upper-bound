module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Log

/-! The single interval restriction in [C, Lemma A.1]. We compare binary
ranks, averaging signs to retain all matching blocks at each level. -/
@[expose] public noncomputable section
namespace GaussCircle.Dual.Pair
open Finset

variable {α β : Type*} {S : Finset α} {I : Finset β} {F : α → β → ℂ} {W : ℝ}

/-- Passing from cutoff n to n+1 separates label n from the remaining
tail. Averaging with a simultaneous sign change cancels the cross terms. -/
private theorem sieve_split (n x y : ℕ) (a b z : ℂ) :
    2 * (if min x (n+1) = min y (n+1) then a*b*z else 0) =
      (if min x n = min y n then a*b*z else 0) +
      (if min x n = min y n then
        (if x = n then -a else a)*(if y = n then -b else b)*z else 0) := by
  have h : min x (n+1) = min y (n+1) ↔ min x n = min y n ∧ (x = n ↔ y = n) := by
    omega
  rw [if_congr h rfl rfl]
  by_cases he : min x n = min y n
  · simp only [he, ite_true, true_and]
    by_cases hx : x = n <;> by_cases hy : y = n <;> simp [hx, hy, two_mul]
  · simp [he]

/-- The projection onto matching blocks has norm at most one for the
bilinear estimate. The labels are truncated at n to make induction finite. -/
private theorem sieve_blocks
    (bound : ∀ (a : α → ℂ) (b : β → ℂ), (∀ i ∈ S, ‖a i‖ ≤ 1) →
      (∀ j ∈ I, ‖b j‖ ≤ 1) → ‖∑ i ∈ S, ∑ j ∈ I, a i*b j*F i j‖ ≤ W)
    (r : α → ℕ) (s : β → ℕ) (n : ℕ) (a : α → ℂ) (b : β → ℂ)
    (ha : ∀ i ∈ S, ‖a i‖ ≤ 1) (hb : ∀ j ∈ I, ‖b j‖ ≤ 1) :
    ‖∑ i ∈ S, ∑ j ∈ I, if min (r i) n = min (s j) n then a i*b j*F i j else 0‖ ≤ W := by
  induction n generalizing a b with
  | zero => simpa using bound a b ha hb
  | succ n ih =>
    let a' := fun i => if r i = n then -a i else a i
    let b' := fun j => if s j = n then -b j else b j
    have ha' (i) (hi : i ∈ S) : ‖a' i‖ ≤ 1 := by
      dsimp only [a']; split <;> simpa using ha i hi
    have hb' (j) (hj : j ∈ I) : ‖b' j‖ ≤ 1 := by
      dsimp only [b']; split <;> simpa using hb j hj
    apply (mul_le_mul_iff_right₀ (by norm_num : (0:ℝ) < 2)).mp
    rw [← Complex.norm_two, ← norm_mul, Complex.norm_two, two_mul W]
    simp only [mul_sum, sieve_split, sum_add_distrib]
    exact (norm_add_le ..).trans (add_le_add (ih a b ha hb) (ih a' b' ha' hb'))

private theorem sieve_bit (x y : ℕ) (z : ℂ) :
    (if y < x then z else 0) =
      (if y/2 < x/2 then z else 0) +
      (if x/2 = y/2 then (if x%2 = 1 then 1 else 0)*(if y%2 = 0 then 1 else 0)*z
        else 0) := by
  by_cases h : y/2 < x/2
  · rw [ite_eq_left (by omega : y < x), ite_eq_left h, ite_eq_right (by omega : x/2 ≠ y/2),
      add_zero]
  rw [ite_eq_right h, zero_add]
  by_cases he : x/2 = y/2
  · rw [ite_eq_left he]
    have lt : y < x ↔ x%2 = 1 ∧ y%2 = 0 := by omega
    rw [if_congr lt rfl rfl]
    by_cases hx : x%2 = 1 <;> by_cases hy : y%2 = 0 <;> simp [hx, hy]
  · rw [ite_eq_right he, ite_eq_right (by omega : ¬y < x)]

/-- Removing the low bit leaves a shorter comparison and a single family
of matching blocks. Each family costs at most W, regardless of its size. -/
private theorem sieve_triangle
    (bound : ∀ (a : α → ℂ) (b : β → ℂ), (∀ i ∈ S, ‖a i‖ ≤ 1) →
      (∀ j ∈ I, ‖b j‖ ≤ 1) → ‖∑ i ∈ S, ∑ j ∈ I, a i*b j*F i j‖ ≤ W)
    (k : ℕ) (r : α → ℕ) (s : β → ℕ)
    (hr : ∀ i, r i < 2^k) (hs : ∀ j, s j < 2^k) :
    ‖∑ i ∈ S, ∑ j ∈ I, if s j < r i then F i j else 0‖ ≤ (k:ℝ)*W := by
  induction k generalizing r s with
  | zero =>
    simp only [pow_zero] at hr
    have h (i) (j) : ¬s j < r i := by have := hr i; omega
    simp [h]
  | succ k ih =>
    simp only [pow_succ] at hr hs
    let r' := fun i => r i / 2
    let s' := fun j => s j / 2
    let a := fun i => if r i % 2 = 1 then (1:ℂ) else 0
    let b := fun j => if s j % 2 = 0 then (1:ℂ) else 0
    have hr' (i) : r' i < 2^k := by have := hr i; unfold r'; omega
    have hs' (j) : s' j < 2^k := by have := hs j; unfold s'; omega
    have blocks := sieve_blocks bound r' s' (2^k) a b
      (fun i _ => by unfold a; split <;> simp) (fun j _ => by unfold b; split <;> simp)
    simp only [min_eq_left (hr' _).le, min_eq_left (hs' _).le] at blocks
    have split :
        (∑ i ∈ S, ∑ j ∈ I, if s j < r i then F i j else 0) =
          (∑ i ∈ S, ∑ j ∈ I, if s' j < r' i then F i j else 0) +
          ∑ i ∈ S, ∑ j ∈ I, if r' i = s' j then a i*b j*F i j else 0 := by
      simp only [← sum_add_distrib]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => sieve_bit (r i) (s j) (F i j)
    rw [split, Nat.cast_succ, add_mul, one_mul]
    exact (norm_add_le ..).trans (add_le_add (ih r' s' hr' hs') blocks)

private theorem sieve_bits (n : ℕ) :
    ((Nat.log 2 n + 1 : ℕ) : ℝ) ≤ 4 * Real.log (2 + n) := by
  have hpow : (2:ℝ) ^ Nat.log 2 n ≤ 2 + n := by
    exact_mod_cast (show 2 ^ Nat.log 2 n ≤ 2 + n by
      have := Nat.pow_log_le_add_one 2 n
      omega)
  have hlog := Real.log_le_log (by positivity) hpow
  rw [Real.log_pow] at hlog
  have htwo : (1:ℝ)/2 ≤ Real.log 2 := by
    linarith only [Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)]
  have hbase := Real.log_le_log (by norm_num : (0:ℝ) < 2)
    (le_add_of_nonneg_right (Nat.cast_nonneg (α:=ℝ) n))
  push_cast
  linarith only [hlog, hbase, htwo,
    mul_le_mul_of_nonneg_left htwo (Nat.cast_nonneg (α:=ℝ) (Nat.log 2 n))]

/-- Count columns strictly below each threshold. A column itself witnesses
strict growth from its value to any larger threshold, even in the presence
of repeated values. -/
private theorem sieve_prefix (T : α → ℝ) (c : β → ℝ) (wn : 0 ≤ W)
    (bound : ∀ (a : α → ℂ) (b : β → ℂ), (∀ i ∈ S, ‖a i‖ ≤ 1) →
      (∀ j ∈ I, ‖b j‖ ≤ 1) → ‖∑ i ∈ S, ∑ j ∈ I, a i*b j*F i j‖ ≤ W) :
    ‖∑ i ∈ S, ∑ j ∈ I, if c j < T i then F i j else 0‖ ≤
      4 * Real.log (2 + I.card) * W := by
  let below := fun t => I.filter fun j => c j < t
  let rank := fun t => (below t).card
  have mono : Monotone below := fun _ _ h =>
    monotone_filter_right I (fun _ _ hj => lt_of_lt_of_le hj h)
  have cmp (j) (hj : j ∈ I) (t : ℝ) : rank (c j) < rank t ↔ c j < t := by
    constructor
    · exact fun h => lt_of_not_ge fun h' => (not_lt_of_ge (card_le_card (mono h'))) h
    · intro h
      refine card_lt_card ⟨mono h.le, fun hsub => ?_⟩
      have mem : j ∈ below (c j) := hsub (mem_filter.mpr ⟨hj, h⟩)
      exact (lt_irrefl _) (mem_filter.mp mem).2
  let k := Nat.log 2 I.card + 1
  have small (t) : rank t < 2^k :=
    (card_filter_le ..).trans_lt (Nat.lt_pow_succ_log_self (by decide : 1 < 2) I.card)
  have eq : (∑ i ∈ S, ∑ j ∈ I, if c j < T i then F i j else 0) =
      ∑ i ∈ S, ∑ j ∈ I, if rank (c j) < rank (T i) then F i j else 0 :=
    sum_congr rfl fun i _ => sum_congr rfl fun j hj => if_congr (cmp j hj (T i)).symm rfl rfl
  rw [eq]
  exact (sieve_triangle bound k (fun i => rank (T i)) (fun j => rank (c j))
    (fun i => small (T i)) (fun j => small (c j))).trans
      (mul_le_mul_of_nonneg_right (sieve_bits I.card) wn)

/-- Single interval separation for scalar bilinear forms [C, Lemma A.1].
The row intervals are half-open and may be empty or reversed. -/
theorem interval_sieve {α β : Type*} (S : Finset α) (I : Finset β)
    (L R : α → ℝ) (c : β → ℝ) (F : α → β → ℂ) {W : ℝ} (wn : 0 ≤ W)
    (bound : ∀ (a : α → ℂ) (b : β → ℂ), (∀ i ∈ S, ‖a i‖ ≤ 1) →
      (∀ j ∈ I, ‖b j‖ ≤ 1) → ‖∑ i ∈ S, ∑ j ∈ I, a i*b j*F i j‖ ≤ W) :
    ‖∑ i ∈ S, ∑ j ∈ I, if L i ≤ c j ∧ c j < R i then F i j else 0‖ ≤
      8 * Real.log (2 + I.card) * W := by
  have eq : (∑ i ∈ S, ∑ j ∈ I, if L i ≤ c j ∧ c j < R i then F i j else 0) =
      (∑ i ∈ S, ∑ j ∈ I, if c j < R i then F i j else 0) -
      ∑ i ∈ S, ∑ j ∈ I, if c j < min (L i) (R i) then F i j else 0 := by
    simp only [← sum_sub_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    by_cases h : c j < R i <;> by_cases g : c j < L i <;> simp [lt_min_iff, h, g, ← not_lt]
  rw [eq]
  refine (norm_sub_le ..).trans ((add_le_add (sieve_prefix R c wn bound)
    (sieve_prefix (fun i => min (L i) (R i)) c wn bound)).trans ?_)
  exact le_of_eq (by ring)

end GaussCircle.Dual.Pair
