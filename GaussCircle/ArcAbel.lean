module

public import GaussCircle.Arc

/-! Abel summation in a cut coordinate of §7.1. The order can have ties.
Strict upper sections suffice, even when an interval endpoint is a site. -/
@[expose] public noncomputable section
namespace GaussCircle.Arc
open Finset

theorem abel_section {ι : Type*} (s : Finset ι) (f w : ι → ℝ) (z : ι → ℂ)
    {C B : ℝ} (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hw : ∀ i ∈ s, 0 ≤ w i ∧ w i ≤ C)
    (hm : ∀ i ∈ s, ∀ j ∈ s, f i ≤ f j → w i ≤ w j)
    (hs : ‖∑ i ∈ s, z i‖ ≤ B)
    (hz : ∀ r : ℝ, ‖∑ i ∈ s.filter (fun i => r < f i), z i‖ ≤ B) :
    ‖∑ i ∈ s, (w i : ℂ) * z i‖ ≤ C * B := by
  induction s using Finset.strongInductionOn generalizing w C with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | h
    · simpa using mul_nonneg hC hB
    obtain ⟨a,ha,lo⟩ := s.exists_min_image f h
    let t := s.filter fun i => f a < f i
    have sub : t ⊆ s := filter_subset _ _
    have lt : t ⊂ s := (ssubset_iff_of_subset sub).mpr
      ⟨a,ha,fun h => (lt_irrefl _ (mem_filter.mp h).2)⟩
    have wa := hw a ha
    have tail := ih t lt (fun i => w i - w a) (C := C - w a) (sub_nonneg.mpr wa.2)
      (fun i hi => ⟨sub_nonneg.mpr (hm a ha i (sub hi) (lo i (sub hi))),
        sub_le_sub (hw i (sub hi)).2 le_rfl⟩)
      (fun i hi j hj h => sub_le_sub (hm i (sub hi) j (sub hj) h) le_rfl)
      (hz (f a)) (fun r => by simpa only [t, filter_filter, max_lt_iff] using hz (max (f a) r))
    have head : ‖(w a : ℂ) * ∑ i ∈ s, z i‖ ≤ w a * B := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg wa.1]
      exact mul_le_mul_of_nonneg_left hs wa.1
    have eq : (∑ i ∈ s, (w i : ℂ) * z i) =
        (∑ i ∈ t, ((w i - w a : ℝ) : ℂ) * z i) + (w a : ℂ) * ∑ i ∈ s, z i := by
      rw [sum_subset sub (f := fun i => ((w i - w a : ℝ) : ℂ) * z i) (by
        intro i hi hn
        have le : f i ≤ f a := le_of_not_gt fun h => hn (mem_filter.mpr ⟨hi,h⟩)
        have he := le_antisymm (hm i hi a ha le) (hm a ha i hi (lo i hi))
        simp [he])]
      simp only [Complex.ofReal_sub, sub_mul, sum_sub_distrib, mul_sum, sub_add_cancel]
    rw [eq]
    exact (norm_add_le _ _).trans ((add_le_add tail head).trans_eq (by ring))

def SectionClosed (f : ℤ × ℤ → ℝ) : Prop :=
  ∀ (K L c : ℝ) (J : Cuts) (r : ℝ), ∃ J' : Cuts,
    (support K L c J).filter (fun i => r < f i) = support K L c J'

private def above (I : Interval) (r : ℝ) : Interval :=
  ⟨I.val ∩ Set.Ioi r, I.property.inter Set.ordConnected_Ioi⟩

theorem section_k : SectionClosed (fun a => a.1) := by
  intro K L c J r
  refine ⟨(above J.1 r, J.2), ?_⟩
  ext a
  simp only [mem_filter, mem_support, above, Set.mem_inter_iff, Set.mem_Ioi]
  tauto

theorem section_l : SectionClosed (fun a => a.2) := by
  intro K L c J r
  refine ⟨(J.1, above J.2.1 r, J.2.2), ?_⟩
  ext a
  simp only [mem_filter, mem_support, above, Set.mem_inter_iff, Set.mem_Ioi]
  tauto

theorem section_ratio : SectionClosed (fun a => (a.2 : ℝ) / Real.sqrt a.1) := by
  intro K L c J r
  refine ⟨(J.1, J.2.1, above J.2.2 r), ?_⟩
  ext a
  simp only [mem_filter, mem_support, above, Set.mem_inter_iff, Set.mem_Ioi]
  tauto

theorem SectionClosed.weight {f : ℤ × ℤ → ℝ} (hf : SectionClosed f)
    {K L c B C : ℝ} {z : ℤ × ℤ → ℂ} (w : ℝ → ℝ)
    (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hw : ∀ J a, a ∈ support K L c J → 0 ≤ f a ∧ 0 ≤ w (f a) ∧ w (f a) ≤ C)
    (hm : ∀ x y, 0 ≤ x → x ≤ y → w x ≤ w y)
    (hz : ∀ J, ‖∑ a ∈ support K L c J, z a‖ ≤ B) (J : Cuts) :
    ‖∑ a ∈ support K L c J, (w (f a) : ℂ) * z a‖ ≤ C * B := by
  refine abel_section _ f (fun a => w (f a)) z hC hB
    (fun a ha => (hw J a ha).2) (fun a ha _ _ h => hm _ _ (hw J a ha).1 h) (hz J) ?_
  intro r
  obtain ⟨J',eq⟩ := hf K L c J r
  rw [eq]
  exact hz J'

end GaussCircle.Arc
