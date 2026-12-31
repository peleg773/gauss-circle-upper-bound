module

public import GaussCircle.Dual.Middle

/-! A uniform bound on an arbitrary clip inside the dual band follows
from the same bound on the nine successive dyadic intervals. -/
@[expose] public noncomputable section
namespace GaussCircle.Dual
open Finset

private theorem split_bound {U B : ℝ} (hu : 0 < U) (hb : 0 ≤ B) (f : ℕ → ℂ)
    (est : ∀ N : ℝ, U/200 ≤ N → N ≤ 2*U → ∀ l u : ℕ,
      (∀ q ∈ Ico l u, N < (q:ℝ) ∧ (q:ℝ) ≤ 2*N) → ‖∑ q ∈ Ico l u, f q‖ ≤ B)
    (n : ℕ) (l u : ℕ) (hl : ∀ q ∈ Ico l u, U/200 < (q:ℝ) ∧
      (q:ℝ) ≤ 2^n*(U/200) ∧ (q:ℝ) ≤ 2*U) :
    ‖∑ q ∈ Ico l u, f q‖ ≤ (n:ℝ)*B := by
  induction n generalizing l u with
  | zero =>
    have he : Ico l u = ∅ := by
      apply eq_empty_of_forall_notMem
      intro q h
      have hh := hl q h
      norm_num at hh
      linarith [hh.1,hh.2.1]
    simp [he]
  | succ n ih =>
    by_cases h : l ≤ u
    · let Y : ℝ := 2^n*(U/200)
      have hp : 0 < Y := by unfold Y; positivity
      let m := max l (min u (⌊Y⌋₊+1))
      have hm : l ≤ m := le_max_left _ _
      have hm' : m ≤ u := max_le h (min_le_left _ _)
      have hlo := ih l m (by
        intro q hq
        obtain ⟨h₁,h₂⟩ := mem_Ico.mp hq
        have hn := hl q (mem_Ico.mpr ⟨h₁,h₂.trans_le hm'⟩)
        exact ⟨hn.1,(Nat.le_floor_iff hp.le).mp (show q ≤ ⌊Y⌋₊ by unfold m at h₂; omega),hn.2.2⟩)
      have high : ‖∑ q ∈ Ico m u, f q‖ ≤ B := by
        rcases (Ico m u).eq_empty_or_nonempty with he | he
        · simpa [he] using hb
        have ho (q : ℕ) (hq : q ∈ Ico m u) :
            Y < (q:ℝ) ∧ (q:ℝ) ≤ 2*Y ∧ (q:ℝ) ≤ 2*U := by
          obtain ⟨h₁,h₂⟩ := mem_Ico.mp hq
          have hn := hl q (mem_Ico.mpr ⟨hm.trans h₁,h₂⟩)
          rw [pow_succ',mul_assoc] at hn
          exact ⟨Nat.lt_of_floor_lt (by unfold m at h₁; omega),hn.2⟩
        obtain ⟨q,hq⟩ := he
        exact est Y (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num)))
          ((ho q hq).1.le.trans (ho q hq).2.2) m u (fun i hi => ⟨(ho i hi).1,(ho i hi).2.1⟩)
      rw [← sum_Ico_consecutive f hm hm', Nat.cast_succ, add_mul, one_mul]
      exact (norm_add_le _ _).trans (add_le_add hlo high)
    · rw [Ico_eq_empty_of_le (le_of_not_ge h),sum_empty,norm_zero]
      positivity

theorem band_split {U B : ℝ} (hu : 0 < U) (hb : 0 ≤ B) (f : ℕ → ℂ)
    (est : ∀ N : ℝ, U/200 ≤ N → N ≤ 2*U → ∀ l u : ℕ,
      (∀ q ∈ Ico l u, N < (q:ℝ) ∧ (q:ℝ) ≤ 2*N) → ‖∑ q ∈ Ico l u, f q‖ ≤ B)
    {l u : ℕ} (hi : Ico l u ⊆ band U) : ‖∑ q ∈ Ico l u, f q‖ ≤ 9*B := by
  have bound (q : ℕ) (hq : q ∈ Ico l u) := band_bounds hu (hi hq)
  simpa using split_bound hu hb f est 9 l u (fun q hq =>
    ⟨by linarith [(bound q hq).1],by linarith [(bound q hq).2],(bound q hq).2⟩)

end GaussCircle.Dual
