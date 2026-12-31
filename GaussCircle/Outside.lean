module

public import GaussCircle.OutsideGap

/-! Sum the two nonstationary tails in each slope class, with the
second derivative estimate used at the extreme classes only. -/
set_option maxHeartbeats 1000000
@[expose] public noncomputable section
namespace GaussCircle.SmallH
open VanDerCorput Finset

def outside {T : ℝ} (b : Block T) (X c : ℝ) := b.indices \ core b X c

def tails {T : ℝ} (b : Block T) (X c : ℝ) (q : ℤ) :=
  (outside b X c).filter fun i => key X c i = q

namespace Middle
variable {T : ℝ} {b : Block T} {X c : ℝ} (d : Middle b X c)
include d

theorem tails_eq {q : ℤ} (hq : q ∈ frequencies b X c) :
    tails b X c q = (fiber b X c q).filter
      (fun i : ℤ => radius b X q < |(i:ℝ)-saddlePoint X c q|) := by
  ext i
  rw [tails,mem_filter,outside,mem_sdiff,mem_filter,mem_fiber]
  constructor
  · rintro ⟨⟨hi,hn⟩,he⟩
    refine ⟨⟨hi,he⟩, lt_of_not_ge fun h => hn ?_⟩
    exact mem_biUnion.mpr ⟨q,hq,mem_filter.mpr ⟨hi,h⟩⟩
  · rintro ⟨⟨hi,he⟩,hl⟩
    refine ⟨⟨hi,?_⟩,he⟩
    intro h
    obtain ⟨k,hk,hik⟩ := mem_biUnion.mp h
    have eq := (d.key_central hk hik).symm.trans he
    subst k
    exact (not_le.mpr hl) (mem_filter.mp hik).2

theorem tails_full {q : ℤ} (hq : q ∉ frequencies b X c) :
    tails b X c q = fiber b X c q := by
  ext i
  rw [tails,mem_filter,outside,mem_sdiff,mem_fiber]
  refine ⟨fun h => ⟨h.1.1,h.2⟩,?_⟩
  rintro ⟨hi,he⟩
  refine ⟨⟨hi,?_⟩,he⟩
  intro h
  obtain ⟨k,hk,hik⟩ := mem_biUnion.mp h
  exact hq (((d.key_central hk hik).symm.trans he) ▸ hk)

theorem tails_bound {q : ℤ} (hq : q ∈ frequencies b X c) :
    ‖∑ i ∈ tails b X c q, e (recip X c i)‖ ≤ 8 * (separation b)⁻¹ := by
  let z := saddlePoint X c q
  let r := radius b X q
  let s := fiber b X c q
  let l := fun i : ℤ => (i:ℝ) < z-r
  let u := fun i : ℤ => z+r < (i:ℝ)
  have hr : 0 ≤ r := by
    unfold r radius
    have := d.vpos
    have : 0 < saddleWeight X q := by linarith [(d.window_params hq).1]
    positivity
  have hd : Disjoint (s.filter l) (s.filter u) := by
    apply disjoint_left.mpr
    intro i hi hj
    have hl := (mem_filter.mp hi).2
    have hu := (mem_filter.mp hj).2
    unfold l at hl
    unfold u at hu
    linarith
  have eq : tails b X c q = s.filter l ∪ s.filter u := by
    rw [d.tails_eq hq]
    ext i
    change i ∈ s.filter (fun i : ℤ => r < |(i:ℝ)-z|) ↔ _
    simp only [mem_union,mem_filter,l,u,← and_or_left,lt_abs]
    constructor
    · rintro ⟨hi, h|h⟩
      · exact ⟨hi,.inr (by linarith)⟩
      · exact ⟨hi,.inl (by linarith)⟩
    · rintro ⟨hi,h|h⟩
      · exact ⟨hi,.inr (by linarith)⟩
      · exact ⟨hi,.inl (by linarith)⟩
  have hmono (i) (hi : i ∈ s) (j) (hj : j ∈ s) (hij : i ≤ j) :=
    d.increasing (mem_fiber.mp hi).1 (mem_fiber.mp hj).1 hij
  have hl : ‖∑ i ∈ s with l i, e (recip X c i)‖ ≤ 4*(separation b)⁻¹ := by
    refine first_derivative _ ((d.fiber_consecutive q).cut l ?_) _ (-q) d.sep_pos
      (fun i hi j hj => hmono i (mem_filter.mp hi).1 j (mem_filter.mp hj).1) (.inr ?_)
    · intro i j k _ _ _ _ hjk _ hk
      exact lt_of_le_of_lt (Int.cast_le.mpr hjk) hk
    · intro i hi
      obtain ⟨hi,hl⟩ := mem_filter.mp hi
      rw [Int.cast_neg,sub_neg_eq_add]
      exact ⟨(fiber_spec hi).1.le,d.left_gap hq (mem_fiber.mp hi).1 hl⟩
  have hu : ‖∑ i ∈ s with u i, e (recip X c i)‖ ≤ 4*(separation b)⁻¹ := by
    refine first_derivative _ ((d.fiber_consecutive q).cut u ?_) _ (-q) d.sep_pos
      (fun i hi j hj => hmono i (mem_filter.mp hi).1 j (mem_filter.mp hj).1) (.inl ?_)
    · intro i j k _ _ _ hij _ hi _
      exact lt_of_lt_of_le hi (Int.cast_le.mpr hij)
    · intro i hi
      obtain ⟨hi,hu⟩ := mem_filter.mp hi
      rw [Int.cast_neg,sub_neg_eq_add]
      exact ⟨d.right_gap hq (mem_fiber.mp hi).1 hu,(fiber_spec hi).2⟩
  rw [eq,sum_union hd]
  exact (norm_add_le _ _).trans (by linarith only [hl,hu])

theorem outside_bound :
    ‖∑ i ∈ outside b X c, e (recip X c i)‖ ≤ 210000000 * budget b := by
  let z := fun q : ℤ => ∑ i ∈ tails b X c q, e (recip X c i)
  have maps (i) (hi : i ∈ outside b X c) : key X c i ∈ classes b X c :=
    mem_image_of_mem _ (mem_sdiff.mp hi).1
  have hB : 0 ≤ 8*(separation b)⁻¹ := by have := d.sep_pos; positivity
  have hw := d.wpos
  have hv := d.vpos
  have he : 8*(separation b)⁻¹ = 33554432*width b / window T b.p b.m := by
    unfold separation
    rw [inv_div]
    ring
  have h (q : ℤ) (_ : q ∈ classes b X c) : ‖z q‖ ≤ 50000000*width b := by
    by_cases hq : q ∈ frequencies b X c
    · apply (d.tails_bound hq).trans
      rw [he]
      exact (div_le_self (by positivity) d.vge).trans (by linarith)
    · unfold z
      rw [d.tails_full hq]
      exact d.fiber_second (d.fiber_consecutive q) (by exact subset_rfl)
  rw [← sum_fiberwise_of_maps_to maps]
  refine (endpoint_bound _ z hB (by positivity : 0 ≤ 50000000*width b)
    (fun q _ hint => d.tails_bound (d.interior_frequency hint)) h).trans ?_
  apply (add_le_add_left (mul_le_mul_of_nonneg_right d.class_count hB)
    (2*(50000000*width b))).trans
  rw [he]
  have eq : 3 * dualLength T b.p b.m * (33554432*width b / window T b.p b.m) =
      100663296 * budget b := by rw [← d.normal]; ring
  linarith only [eq,d.wle,d.wpos]

end Middle
end GaussCircle.SmallH
