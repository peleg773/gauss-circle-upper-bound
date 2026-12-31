module

public import GaussCircle.Dual.OrdinateSpacingSargos

/-! Reduce a tolerance for integer labels to equality. The labels may
repeat. Orient a pair toward the endpoint with larger multiplicity. -/
@[expose] public noncomputable section
namespace GaussCircle.Dual.Pair
open Finset

variable {ι : Type*}

def coincidences (I : Finset ι) (f : ι → ℕ) := (I ×ˢ I).filter fun w => f w.1 = f w.2

theorem label_spacing (I : Finset ι) (f : ι → ℕ) {B : ℝ} (bp : 0 ≤ B) :
    ((closeOrdinatePairs I (fun x => f x) B).card : ℝ) ≤
      2*(2*B+1)*((coincidences I f).card : ℝ) := by
  let d (x : ι) := (I.filter fun y => f x = f y).card
  let R (x y : ι) := |(f x:ℝ)-f y| ≤ B ∧ d y ≤ d x
  have row (x : ι) : (I.filter (R x)).card ≤ (2*⌊B⌋₊+1)*d x := by
    let S := I.filter (R x)
    let J := Icc (f x-⌊B⌋₊) (f x+⌊B⌋₊)
    have maps : ∀ y ∈ S, f y ∈ J := by
      intro y hy
      obtain ⟨l,u⟩ := abs_le.mp (mem_filter.mp hy).2.1
      have dist (i j : ℕ) (h : (i:ℝ)-j ≤ B) : i-j ≤ ⌊B⌋₊ := by
        rcases le_total i j with e|e
        · simp [Nat.sub_eq_zero_of_le e]
        exact Nat.le_floor (by rw [Nat.cast_sub e]; exact h)
      have a := dist _ _ u
      have b := dist (f y) (f x) (by linarith only [l])
      exact mem_Icc.mpr (by omega)
    have one (j : ℕ) : (S.filter fun y => f y = j).card ≤ d x := by
      rcases (S.filter fun y => f y = j).eq_empty_or_nonempty with he|hne
      · simp [he]
      obtain ⟨y,hy⟩ := hne
      obtain ⟨hy₁,eq⟩ := mem_filter.mp hy
      subst j
      refine le_trans ?_ (mem_filter.mp hy₁).2.2
      exact card_le_card fun z hz => mem_filter.mpr
        ⟨(mem_filter.mp (mem_filter.mp hz).1).1,(mem_filter.mp hz).2.symm⟩
    have sz : J.card ≤ 2*⌊B⌋₊+1 := by unfold J; rw [Nat.card_Icc]; omega
    have eq := sum_fiberwise_of_maps_to maps (fun _ => (1:ℕ))
    simp only [sum_const,nsmul_eq_mul,mul_one] at eq
    exact eq.symm.trans_le ((sum_le_sum (fun j _ => one j)).trans
      (by rw [sum_const,nsmul_eq_mul]; exact Nat.mul_le_mul_right _ sz))
  let E (x y : ι) : ℕ := if R x y then 1 else 0
  have a : (∑ x ∈ I, ∑ y ∈ I, E x y) ≤ (2*⌊B⌋₊+1)*(coincidences I f).card := by
    have eq : (coincidences I f).card = ∑ x ∈ I, d x := by
      simp only [coincidences,card_filter,sum_product,d]
    rw [eq,mul_sum]
    exact sum_le_sum fun x _ => by simpa only [card_filter,E] using row x
  have bound : (closeOrdinatePairs I (fun x => f x) B).card ≤
      2*((2*⌊B⌋₊+1)*(coincidences I f).card) := by
    rw [closeOrdinatePairs,card_filter,sum_product]
    apply le_trans (b:=∑ x ∈ I, ∑ y ∈ I, (E x y+E y x))
    · refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
      dsimp only
      split
      · rename_i h
        rcases le_total (d y) (d x) with u|u
        · exact le_add_right (ge_of_eq (ite_eq_left (show R x y from ⟨h,u⟩)))
        · exact le_add_left (ge_of_eq (ite_eq_left (show R y x from
            ⟨(abs_sub_comm ..).trans_le h,u⟩)))
      · exact Nat.zero_le _
    · simp only [sum_add_distrib]
      rw [sum_comm (f:=fun x y => E y x),two_mul]
      exact add_le_add a a
  apply (Nat.cast_le.mpr bound).trans
  push_cast
  rw [← mul_assoc]
  gcongr
  exact Nat.floor_le bp

end GaussCircle.Dual.Pair
