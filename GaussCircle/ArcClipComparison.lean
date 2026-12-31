module

public import GaussCircle.VanDerCorputSecond

/-! Compare the integer slope interval used by Poisson summation with
the image of a real cut by the reference slope. A cut with no integer
points may still have a nonempty image. -/
set_option maxHeartbeats 1200000
@[expose] public noncomputable section
namespace GaussCircle.Arc.Third
open Finset VanDerCorput

def seen (S : Finset ℤ) (g : ℝ → ℝ) :=
  if h : S.Nonempty then Icc ⌈g (S.max' h)⌉ ⌊g (S.min' h)⌋ else ∅

structure Comparison (A : Set ℝ) (S F : Finset ℤ) (f g : ℝ → ℝ) (B : ℝ) : Prop where
  interval : A.OrdConnected
  lattice : ∀ i : ℤ, i ∈ S ↔ (i:ℝ) ∈ A
  image : ∀ q : ℤ, q ∈ F ↔ ∃ x ∈ A, f x = q
  cont : ContinuousOn f A
  nn : 0 ≤ B
  step : ∀ x ∈ A, ∀ y ∈ A, y ≤ x+1 → f x - f y ≤ B
  gap : ∀ x ∈ A, |g x - f x| ≤ B

namespace Comparison

variable {A : Set ℝ} {S F : Finset ℤ} {f g : ℝ → ℝ} {B : ℝ}

private theorem pair_count (L U : ℝ) {D : Finset ℤ} (nn : 0 ≤ B)
    (sub : ∀ q ∈ D, |(q:ℝ)-L| ≤ B ∨ |(q:ℝ)-U| ≤ B) :
    (D.card:ℝ) ≤ 2*(2*B+1) := by
  let part (x : ℝ) := D.filter fun q : ℤ => |(q:ℝ)-x| ≤ B
  have h (x : ℝ) : ((part x).card:ℝ) ≤ 2*B+1 := by
    apply card_le_of_span (by positivity)
    intro i hi j hj _
    linarith only [(abs_le.mp (mem_filter.mp hi).2).1,(abs_le.mp (mem_filter.mp hj).2).2]
  have hs : D ⊆ part L ∪ part U := fun q hq => mem_union.mpr
    ((sub q hq).imp (fun e => mem_filter.mpr ⟨hq,e⟩) (fun e => mem_filter.mpr ⟨hq,e⟩))
  have hc := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card hs).trans (card_union_le _ _))
  rw [Nat.cast_add] at hc
  linarith only [h L,h U,hc]

variable (p : Comparison A S F f g B)
include p

theorem counts : ((seen S g \ F).card:ℝ) ≤ 2*(2*B+1) ∧
    ((F \ seen S g).card:ℝ) ≤ 2*(2*B+1) := by
  have nn := p.nn
  by_cases h : S.Nonempty
  · let i := S.min' h
    let j := S.max' h
    have hi : (i:ℝ) ∈ A := (p.lattice _).mp (S.min'_mem h)
    have hj : (j:ℝ) ∈ A := (p.lattice _).mp (S.max'_mem h)
    have ij : (i:ℝ) ≤ j := Int.cast_le.mpr (S.min'_le _ (S.max'_mem h))
    have gi := abs_le.mp (p.gap _ hi)
    have gj := abs_le.mp (p.gap _ hj)
    have cut (q : ℤ) : q ∈ seen S g ↔ g j ≤ q ∧ (q:ℝ) ≤ g i := by
      rw [seen,dite_eq_left h,mem_Icc,Int.ceil_le,Int.le_floor]
    constructor
    · apply pair_count (f i) (f j) nn
      intro q hq
      obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hq
      obtain ⟨l,u⟩ := (cut q).mp h₁
      by_cases a : (q:ℝ) ≤ f i
      · by_cases b : f j ≤ q
        · obtain ⟨x,hx,e⟩ := intermediate_value_Icc' ij
            (p.cont.mono (p.interval.out hi hj)) (show (q:ℝ) ∈ Set.Icc (f j) (f i) from ⟨b,a⟩)
          exact (h₂ ((p.image q).mpr ⟨x,p.interval.out hi hj hx,e⟩)).elim
        · exact Or.inr (abs_le.mpr (by constructor <;> linarith))
      · exact Or.inl (abs_le.mpr (by constructor <;> linarith))
    · apply pair_count (f i) (f j) nn
      intro q hq
      obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hq
      obtain ⟨x,hx,e⟩ := (p.image q).mp h₁
      have lo : (i:ℝ) ≤ x+1 := by
        by_contra! hl
        have ha := p.interval.out hx hi (show (⌈x⌉:ℝ) ∈ Set.Icc x i from
          ⟨Int.le_ceil x, (Int.ceil_lt_add_one x).le.trans hl.le⟩)
        exact (not_lt.mpr (Int.cast_le.mpr (S.min'_le _ ((p.lattice _).mpr ha)) : (i:ℝ) ≤ ⌈x⌉))
          ((Int.ceil_lt_add_one x).trans hl)
      have up : x ≤ j+1 := by
        by_contra! hl
        have ha := p.interval.out hj hx (show (⌊x⌋:ℝ) ∈ Set.Icc (j:ℝ) x from
          ⟨by linarith only [hl,Int.lt_floor_add_one x],Int.floor_le x⟩)
        have hh : (⌊x⌋:ℝ) ≤ j := Int.cast_le.mpr (S.le_max' _ ((p.lattice _).mpr ha))
        linarith only [hl,hh,Int.lt_floor_add_one x]
      rw [cut] at h₂
      rcases not_and_or.mp h₂ with l|u
      · right
        rw [← e,abs_le]
        constructor <;> linarith only [p.step _ hj _ hx up,gj.2,l,e]
      · left
        rw [← e,abs_le]
        constructor <;> linarith only [p.step _ hx _ hi lo,gi.1,u,e]
  · rw [seen,dite_eq_right h,empty_sdiff,sdiff_empty,card_empty,Nat.cast_zero]
    refine ⟨by positivity,?_⟩
    apply le_trans (b:=B+1) _ (by linarith)
    apply card_le_of_span nn
    intro i hi j hj _
    obtain ⟨x,hx,ex⟩ := (p.image _).mp hj
    obtain ⟨y,hy,ey⟩ := (p.image _).mp hi
    rw [← ex,← ey]
    apply p.step _ hx _ hy
    by_contra! hl
    have ha := p.interval.out hx hy (show (⌈x⌉:ℝ) ∈ Set.Icc x y from
      ⟨Int.le_ceil x,(Int.ceil_lt_add_one x).le.trans hl.le⟩)
    exact h ⟨_,(p.lattice _).mpr ha⟩

theorem bound (w : ℤ → ℂ) {M : ℝ} (hm : 0 ≤ M)
    (hw : ∀ q ∈ seen S g ∪ F, ‖w q‖ ≤ M) :
    ‖(∑ q ∈ seen S g, w q) - ∑ q ∈ F, w q‖ ≤ 4*(2*B+1)*M := by
  have e {D : Finset ℤ} (hs : D ⊆ seen S g ∪ F) (hc : (D.card:ℝ) ≤ 2*(2*B+1)) :
      ‖∑ q ∈ D, w q‖ ≤ 2*(2*B+1)*M := by
    apply (norm_sum_le_of_le D (fun q hq => hw q (hs hq))).trans
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hc hm
  rw [← sum_sdiff_sub_sum_sdiff]
  apply (norm_sub_le _ _).trans
  refine (add_le_add (e (fun q hq => mem_union_left _ (mem_sdiff.mp hq).1) p.counts.1)
    (e (fun q hq => mem_union_right _ (mem_sdiff.mp hq).1) p.counts.2)).trans_eq (by ring)

end Comparison
end GaussCircle.Arc.Third
