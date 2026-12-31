module

public import GaussCircle.SeparationWhitney

/-! Counting the indices of a block and the ordered pairs at one
Whitney scale in §6. -/
@[expose] public noncomputable section
open Finset
namespace GaussCircle.Sieve.Separation.Whitney

variable {J n : ℕ} {s r : ℝ}

private theorem card_le_span_add_one (t : Finset (Fin J)) {L : ℝ} (hL : 0 ≤ L)
    (span : ∀ k ∈ t, ∀ l ∈ t, |(k.val : ℝ) - l.val| ≤ L) :
    (t.card : ℝ) ≤ L + 1 := by
  rcases t.eq_empty_or_nonempty with rfl | ht
  · simp only [card_empty, Nat.cast_zero]
    positivity
  have sub : t ⊆ Icc (t.min' ht) (t.max' ht) :=
    fun _ hk => mem_Icc.mpr ⟨min'_le _ _ hk, le_max' _ _ hk⟩
  have hle : (t.min' ht).val ≤ (t.max' ht).val := min'_le _ _ (t.max'_mem ht)
  calc
    _ ≤ ((Icc (t.min' ht) (t.max' ht)).card : ℝ) := by exact_mod_cast card_le_card sub
    _ ≤ _ := by
      rw [Fin.card_Icc, Nat.cast_sub (Nat.le_succ_of_le hle), Nat.cast_succ]
      linarith [(abs_le.mp (span _ (t.max'_mem ht) _ (t.min'_mem ht))).2]

/-- The caps in a block are disjoint and their union spans at most J s. -/
theorem indices_le (S : Caps J)
    (hd : (↑S : Set (Finset (Fin J))).PairwiseDisjoint id)
    (hs : 1 ≤ (J : ℝ)*s)
    (span : ∀ θ ∈ S, ∀ φ ∈ S, ∀ k ∈ θ, ∀ l ∈ φ, |(k.val : ℝ) - l.val| ≤ J*s) :
    (∑ θ ∈ S, (θ.card : ℝ)) ≤ 2*J*s := by
  calc
    _ = ((S.biUnion id).card : ℝ) := by rw [card_biUnion hd, Nat.cast_sum]; rfl
    _ ≤ (J : ℝ)*s + 1 := by
      apply card_le_span_add_one _ (zero_le_one.trans hs)
      intro k hk l hl
      obtain ⟨θ, hθ, hk⟩ := mem_biUnion.mp hk
      obtain ⟨φ, hφ, hl⟩ := mem_biUnion.mp hl
      exact span θ hθ φ hφ k hk l hl
    _ ≤ _ := by linarith

/-- For fixed k, inserting k into its row of off-diagonal partners
cancels the extra endpoint in the integer interval count. -/
theorem mass_le (S : Caps J) (tag : Fin J → Fin J → Option (Fin n)) (i : Fin n)
    (hr : 0 < r) (idx : (∑ θ ∈ S, (θ.card : ℝ)) ≤ 2*J*s)
    (dist : ∀ θ ∈ S, ∀ k ∈ θ, ∀ l ∈ θ, tag k l = some i →
      k ≠ l ∧ |(k.val : ℝ) - l.val| ≤ 4*J*r) :
    pairMass S tag (some i) ≤ 32*(J : ℝ)^2*r*s := by
  have hR : 0 ≤ 4*(J : ℝ)*r := by positivity
  unfold pairMass grouped
  calc
    _ ≤ ∑ θ ∈ S, (θ.card : ℝ) * (16*J*r) := by
      refine sum_le_sum fun θ hθ => ?_
      rw [← nsmul_eq_mul, ← sum_const]
      refine sum_le_sum fun k hk => ?_
      rw [sum_boole]
      let t := θ.filter fun l => tag k l = some i
      have hnot : k ∉ t := fun h => (dist θ hθ k hk k hk (mem_filter.mp h).2).1 rfl
      have near (l : Fin J) (hl : l ∈ insert k t) : |(k.val : ℝ) - l.val| ≤ 4*J*r := by
        rcases mem_insert.mp hl with rfl | hl
        · simpa using hR
        obtain ⟨hl, he⟩ := mem_filter.mp hl
        exact (dist θ hθ k hk l hl he).2
      have hcard := card_le_span_add_one (insert k t) (add_nonneg hR hR) (by
        intro l hl m hm
        refine (abs_sub_le _ (k.val : ℝ) _).trans (add_le_add ?_ (near m hm))
        rw [abs_sub_comm]
        exact near l hl)
      rw [card_insert_of_notMem hnot, Nat.cast_add, Nat.cast_one] at hcard
      change (t.card : ℝ) ≤ 16*J*r
      linarith only [hcard, hR]
    _ ≤ (2*J*s) * (16*J*r) := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right idx (by positivity)
    _ = _ := by ring

end GaussCircle.Sieve.Separation.Whitney
