module

public import GaussCircle.VanDerCorput

/-! A second derivative bound by splitting the successive differences
according to their nearest integer and the distance to that integer. -/
@[expose] public noncomputable section
namespace GaussCircle.VanDerCorput

open Finset

theorem card_Icc_cast {a b : ℤ} (h : a ≤ b) :
    ((Icc a b).card : ℝ) = (b : ℝ) + 1 - a := by
  rw [Int.card_Icc, ← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
  push_cast
  rfl

theorem card_le_of_span {s : Finset ℤ} {L : ℝ} (hL : 0 ≤ L)
    (hl : ∀ i ∈ s, ∀ j ∈ s, i ≤ j → (j : ℝ) - i ≤ L) :
    (s.card : ℝ) ≤ L+1 := by
  rcases s.eq_empty_or_nonempty with rfl | hn
  · simp; linarith
  have hs : s ⊆ Icc (s.min' hn) (s.max' hn) :=
    fun i hi => mem_Icc.mpr ⟨min'_le _ _ hi, le_max' _ _ hi⟩
  have hab := min'_le _ _ (max'_mem _ hn)
  calc
    _ ≤ ((Icc (s.min' hn) (s.max' hn)).card : ℝ) := by exact_mod_cast card_le_card hs
    _ ≤ _ := by
      rw [card_Icc_cast hab]
      linarith [hl _ (min'_mem _ hn) _ (max'_mem _ hn) hab]

theorem Consecutive.cut {s : Finset ℤ} (hc : Consecutive s)
    (p : ℤ → Prop) [DecidablePred p]
    (hp : ∀ ⦃i j k⦄, i ∈ s → j ∈ s → k ∈ s → i ≤ j → j ≤ k → p i → p k → p j) :
    Consecutive (s.filter p) := by
  intro i j k hi hk hij hjk
  obtain ⟨hi, pi⟩ := mem_filter.mp hi
  obtain ⟨hk, pk⟩ := mem_filter.mp hk
  have hj := hc hi hk hij hjk
  exact mem_filter.mpr ⟨hj, hp hi hj hk hij hjk pi pk⟩

/-- Both sides of an integer contribute by the first difference test.
The central interval contains at most 1 + 2/δ indices. -/
private theorem one_bucket (s : Finset ℤ) (hc : Consecutive s) (f : ℤ → ℝ) (k : ℤ)
    {δ : ℝ} (hδ : 0 < δ) (hd : δ ≤ 1)
    (hm : ∀ i ∈ s, ∀ j ∈ s, i ≤ j → δ^2 * ((j : ℝ) - i) ≤ step f j - step f i)
    (hs : ∀ i ∈ s, -(1/2) ≤ step f i - k ∧ step f i - k ≤ 1/2) :
    ‖∑ i ∈ s, e (f i)‖ ≤ 11 * δ⁻¹ := by
  have mon (i) (hi : i ∈ s) (j) (hj : j ∈ s) (hij : i ≤ j) : step f i ≤ step f j := by
    have hi' : (i : ℝ) ≤ j := by exact_mod_cast hij
    linarith [hm i hi j hj hij, mul_nonneg (sq_nonneg δ) (sub_nonneg.mpr hi')]
  let p := fun i => δ ≤ step f i - k
  let q := fun i => step f i - k ≤ -δ
  let t := s.filter (fun i => ¬p i)
  have ts : t ⊆ s := filter_subset _ _
  have tc : Consecutive t := by
    apply hc.cut
    intro i j l _ hj hl _ hjl _ pl
    exact fun pj => pl (by dsimp [p] at *; linarith [mon j hj l hl hjl])
  have hp : ‖∑ i ∈ s with p i, e (f i)‖ ≤ 4 * δ⁻¹ := by
    refine first_derivative _ (hc.cut p ?_) _ k hδ (fun i hi j hj =>
      mon i (mem_filter.mp hi).1 j (mem_filter.mp hj).1) (.inl ?_)
    · intro i j l hi hj _ hij _ pi _
      dsimp only [p] at pi ⊢
      linarith [mon i hi j hj hij]
    · intro i hi
      exact ⟨(mem_filter.mp hi).2, (hs i (mem_filter.mp hi).1).2⟩
  have hq : ‖∑ i ∈ t with q i, e (f i)‖ ≤ 4 * δ⁻¹ := by
    refine first_derivative _ (tc.cut q ?_) _ k hδ (fun i hi j hj =>
      mon i (ts (mem_filter.mp hi).1) j (ts (mem_filter.mp hj).1)) (.inr ?_)
    · intro i j l _ hj hl _ hjl _ ql
      dsimp only [q] at ql ⊢
      linarith [mon j (ts hj) l (ts hl) hjl]
    · intro i hi
      exact ⟨(hs i (ts (mem_filter.mp hi).1)).1, (mem_filter.mp hi).2⟩
  let u := t.filter (fun i => ¬q i)
  have hu : ‖∑ i ∈ u, e (f i)‖ ≤ 3 * δ⁻¹ := by
    refine (norm_sum_e_le _ _).trans ((card_le_of_span (L := 2 * δ⁻¹) (by positivity) ?_).trans ?_)
    · intro i hi j hj hij
      obtain ⟨hit, hiq⟩ := mem_filter.mp hi
      obtain ⟨hjt, _⟩ := mem_filter.mp hj
      have hjp := (mem_filter.mp hjt).2
      dsimp only [q] at hiq
      dsimp only [p] at hjp
      apply (mul_le_mul_iff_of_pos_left (sq_pos_of_pos hδ)).mp
      rw [show δ^2 * (2 * δ⁻¹) = 2 * δ by field_simp]
      linarith [hm i (ts hit) j (ts hjt) hij]
    · linarith [one_le_inv₀ hδ |>.mpr hd]
  rw [← sum_filter_add_sum_filter_not s p]
  refine (norm_add_le _ _).trans ?_
  change _ + ‖∑ i ∈ t, e (f i)‖ ≤ _
  rw [← sum_filter_add_sum_filter_not t q]
  exact (add_le_add hp ((norm_add_le _ _).trans (add_le_add hq hu))).trans (by ring_nf; exact le_rfl)

/-- Discrete second derivative test. On an interval of span L, the first
differences have slopes between δ² and Aδ². The estimate is uniform over
the starting slope, including arbitrarily many crossings of integers. -/
theorem second_derivative (s : Finset ℤ) (hc : Consecutive s) (f : ℤ → ℝ)
    {δ A L : ℝ} (hδ : 0 < δ) (ha : 1 ≤ A) (hl : 1 ≤ L)
    (hlen : ∀ i ∈ s, ∀ j ∈ s, i ≤ j → (j : ℝ) - i ≤ L)
    (hm : ∀ i ∈ s, ∀ j ∈ s, i ≤ j →
      δ^2 * ((j : ℝ) - i) ≤ step f j - step f i ∧
      step f j - step f i ≤ A * δ^2 * ((j : ℝ) - i)) :
    ‖∑ i ∈ s, e (f i)‖ ≤ 11 * (A * L * δ + 2 * δ⁻¹) := by
  have hL : 0 < L := by linarith
  have hA : 0 < A := by linarith
  rcases le_total δ 1 with hd | hd
  case inr =>
    refine (norm_sum_e_le _ _).trans ((card_le_of_span hL.le hlen).trans ?_)
    have h : 1 * L * 1 ≤ A * L * δ := by gcongr
    linarith [inv_pos.mpr hδ]
  rcases s.eq_empty_or_nonempty with rfl | hn
  · rw [sum_empty, norm_zero]; positivity
  let key := fun i => ⌊step f i + 1/2⌋
  have key_le (i) : (key i : ℝ) ≤ step f i + 1/2 := Int.floor_le _
  have key_lt (i) : step f i + 1/2 < (key i : ℝ) + 1 := Int.lt_floor_add_one _
  have mono (i) (hi : i ∈ s) (j) (hj : j ∈ s) (hij : i ≤ j) : key i ≤ key j := by
    have hi' : (i : ℝ) ≤ j := by exact_mod_cast hij
    apply Int.floor_mono
    linarith [(hm i hi j hj hij).1, mul_nonneg (sq_nonneg δ) (sub_nonneg.mpr hi')]
  let a := s.min' hn
  let b := s.max' hn
  have sa : a ∈ s := min'_mem _ _
  have sb : b ∈ s := max'_mem _ _
  have ab : a ≤ b := min'_le _ _ sb
  let ks := Icc (key a) (key b)
  have maps (i) (hi : i ∈ s) : key i ∈ ks :=
    mem_Icc.mpr ⟨mono a sa i hi (min'_le _ _ hi), mono i hi b sb (le_max' _ _ hi)⟩
  have hk : (ks.card : ℝ) ≤ A * δ^2 * L + 2 := by
    unfold ks
    rw [card_Icc_cast (mono _ sa _ sb ab)]
    have hu := (hm a sa b sb ab).2.trans
      (mul_le_mul_of_nonneg_left (hlen a sa b sb ab) (by positivity))
    linarith [key_le b, key_lt a]
  have bucket (k : ℤ) : ‖∑ i ∈ s with key i = k, e (f i)‖ ≤ 11 * δ⁻¹ := by
    refine one_bucket _ (hc.cut _ ?_) _ k hδ hd (fun i hi j hj hij =>
      (hm i (mem_filter.mp hi).1 j (mem_filter.mp hj).1 hij).1) ?_
    · intro i j l hi hj hl' hij hjl hi' hl''
      exact le_antisymm ((mono j hj l hl' hjl).trans_eq hl'')
        (hi' ▸ mono i hi j hj hij)
    · intro i hi
      rw [← (mem_filter.mp hi).2]
      constructor <;> linarith [key_le i, key_lt i]
  rw [← sum_fiberwise_of_maps_to maps]
  refine (norm_sum_le_of_le ks (fun k _ => bucket k)).trans ?_
  rw [sum_const, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hk (by positivity : 0 ≤ 11 * δ⁻¹)).trans_eq ?_
  field_simp

end GaussCircle.VanDerCorput
