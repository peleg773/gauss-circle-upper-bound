module

public import GaussCircle.ArcHorizontal

/-! The angular cut on p. 24. One direction per gap between distinct
slopes, including both exterior gaps, suffices for every interval. -/
@[expose] public noncomputable section
namespace GaussCircle.Arc.Horizontal
open Finset

def half (S : Finset Site) (r : ℝ) :=
  S.filter fun p => (p.1:ℝ) - r*p.2 < 0

private theorem gap_above (T : Finset ℝ) (t : ℝ) :
    ∃ r : ℝ, t < r ∧ ∀ x ∈ T, t < x → r < x := by
  let U := T.filter (t < ·)
  rcases U.eq_empty_or_nonempty with h | h
  · obtain ⟨r,hr⟩ := exists_gt t
    refine ⟨r,hr,fun x hx htx => ?_⟩
    have hxU : x ∈ U := mem_filter.mpr ⟨hx,htx⟩
    simp [h] at hxU
  obtain ⟨r,hr,hr'⟩ := exists_between (mem_filter.mp (U.min'_mem h)).2
  exact ⟨r,hr,fun x hx htx => hr'.trans_le (U.min'_le x (mem_filter.mpr ⟨hx,htx⟩))⟩

/-- Every lower set cuts out a prefix of the finite slope set. For a nonempty
prefix take the gap after its last slope, otherwise take the bottom gap. -/
private theorem lower_cuts (T : Finset ℝ) :
    ∃ D : Finset ℝ, D.Nonempty ∧ D.card ≤ T.card + 1 ∧
      (∀ r ∈ D, ∀ x ∈ T, x ≠ r) ∧
      ∀ A : Set ℝ, IsLowerSet A → ∃ r ∈ D, ∀ x ∈ T, (x < r ↔ x ∈ A) := by
  classical
  choose g left right using gap_above T
  obtain ⟨b,hb⟩ := T.bddBelow
  obtain ⟨a,ha⟩ := exists_lt b
  have bottom (x : ℝ) (hx : x ∈ T) : a < x := ha.trans_le (hb hx)
  refine ⟨insert a (T.image g),⟨a,mem_insert_self ..⟩,
    (card_insert_le ..).trans (Nat.add_le_add_right card_image_le 1),?_,?_⟩
  · intro r hr x hx
    rcases mem_insert.mp hr with rfl | hr
    · exact (bottom x hx).ne'
    obtain ⟨t,_,rfl⟩ := mem_image.mp hr
    rcases le_or_gt x t with h | h
    · exact (h.trans_lt (left t)).ne
    · exact (right t x hx h).ne'
  intro A hA
  let U := T.filter (· ∈ A)
  rcases U.eq_empty_or_nonempty with h | h
  · refine ⟨a,mem_insert_self ..,fun x hx => ⟨fun h' => ((bottom x hx).not_gt h').elim,?_⟩⟩
    intro h'
    have hxU : x ∈ U := mem_filter.mpr ⟨hx,h'⟩
    simp [h] at hxU
  obtain ⟨ht,htA⟩ := mem_filter.mp (U.max'_mem h)
  refine ⟨g (U.max' h),mem_insert_of_mem (mem_image_of_mem g ht),fun x hx => ⟨?_,?_⟩⟩
  · intro hxg
    exact hA (le_of_not_gt fun h' => (right _ x hx h').not_gt hxg) htA
  · intro hxA
    exact (U.le_max' x (mem_filter.mpr ⟨hx,hxA⟩)).trans_lt (left _)

/-- The same directions work for all intervals and all coefficients. The
directions avoid every site, even when several sites have the same slope. -/
theorem directions (S : Finset Site) (pos : ∀ p ∈ S, 0 < p.2) :
    ∃ D : Finset ℝ, D.Nonempty ∧ D.card ≤ S.card + 1 ∧
      (∀ r ∈ D, ∀ p ∈ S, (p.1:ℝ) - r*p.2 ≠ 0) ∧
      ∀ K : Interval, ∃ r ∈ D, ∃ s ∈ D, ∀ c x y,
        poly (angular S K) c x y = poly (half S s) c x y - poly (half S r) c x y := by
  classical
  let f := fun p : Site => (p.1:ℝ) / p.2
  obtain ⟨D,hD,card,avoid,cut⟩ := lower_cuts (S.image f)
  refine ⟨D,hD,card.trans (Nat.add_le_add_right card_image_le 1),?_,?_⟩
  · intro r hr p hp he
    exact avoid r hr _ (mem_image_of_mem f hp)
      ((div_eq_iff (Int.cast_pos.mpr (pos p hp)).ne').mpr (sub_eq_zero.mp he))
  have realize (A : Set ℝ) (hA : IsLowerSet A) :
      ∃ r ∈ D, ∀ p, p ∈ half S r ↔ p ∈ S ∧ f p ∈ A := by
    obtain ⟨r,hr,h⟩ := cut A hA
    refine ⟨r,hr,fun p => ?_⟩
    rw [half,mem_filter]
    apply and_congr_right
    intro hp
    rw [sub_neg, ← div_lt_iff₀ (Int.cast_pos.mpr (pos p hp))]
    exact h _ (mem_image_of_mem f hp)
  intro K
  -- Removing the interval from its downward closure leaves another lower set.
  let A := {x : ℝ | ∃ z ∈ K.val, x ≤ z}
  have hA : IsLowerSet A := by
    rintro x y hxy ⟨z,hz,hy⟩
    exact ⟨z,hz,hxy.trans hy⟩
  have hB : IsLowerSet (A \ K.val) := by
    rintro x y hxy ⟨hy,hn⟩
    obtain ⟨z,hz,hyz⟩ := hy
    exact ⟨⟨z,hz,hxy.trans hyz⟩,fun hx => hn (K.property.out hx hz ⟨hxy,hyz⟩)⟩
  obtain ⟨r,hr,lo⟩ := realize _ hB
  obtain ⟨s,hs,hi⟩ := realize _ hA
  have sub : half S r ⊆ half S s := by
    intro p hp
    obtain ⟨hp,hpA,_⟩ := (lo p).mp hp
    exact (hi p).mpr ⟨hp,hpA⟩
  have diff : angular S K = half S s \ half S r := by
    ext p
    rw [angular,mem_filter,mem_sdiff,hi,lo]
    constructor
    · rintro ⟨hp,hk⟩
      exact ⟨⟨hp,_,hk,le_rfl⟩,fun h => h.2.2 hk⟩
    · rintro ⟨⟨hp,ha⟩,hn⟩
      exact ⟨hp,by_contra fun h => hn ⟨hp,ha,h⟩⟩
  refine ⟨r,hr,s,hs,fun c x y => ?_⟩
  rw [diff,poly,poly,poly,sum_sdiff_eq_sub sub]

theorem angular_le {S : Finset Site} {D : Finset ℝ} (hD : D.Nonempty)
    (split : ∀ K : Interval, ∃ r ∈ D, ∃ s ∈ D, ∀ c x y,
      poly (angular S K) c x y = poly (half S s) c x y - poly (half S r) c x y)
    (K : Interval) (c : Site → ℂ) (x y : ℝ) :
    ‖poly (angular S K) c x y‖ ≤ 2 * D.sup' hD (fun r => ‖poly (half S r) c x y‖) := by
  obtain ⟨r,hr,s,hs,e⟩ := split K
  rw [e,two_mul]
  have bound (t : ℝ) (ht : t ∈ D) :=
    le_sup' (fun u => ‖poly (half S u) c x y‖) ht
  exact (norm_sub_le ..).trans (add_le_add (bound s hs) (bound r hr))

end GaussCircle.Arc.Horizontal
