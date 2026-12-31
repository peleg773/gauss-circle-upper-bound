module

public import GaussCircle.Dual.PairLegendre

/-! The two-group reduction for [C, (4.16)]. We use a variant of (A.4)
with doubled tolerance in each group. -/

@[expose] public noncomputable section
namespace GaussCircle.Dual.Pair
open Finset

variable {ι : Type*}

/-- Ordered pairs, including the diagonal, at distance at most δ. -/
def closeOrdinatePairs (I : Finset ι) (f : ι → ℝ) (δ : ℝ) :=
  (I ×ˢ I).filter fun w => |f w.1 - f w.2| ≤ δ

private theorem sum_close_rows (I : Finset ι) (f : ι → ℝ) (δ : ℝ) :
    (∑ x ∈ I, (I.filter fun y => |f x - f y| ≤ δ).card) =
      (closeOrdinatePairs I f δ).card := by
  simp only [closeOrdinatePairs, card_filter, sum_product]

/-- Charge a near pair to the endpoint with more neighbors in its own
group at radius 2δ. All neighbors of x at radius δ in a given group
are within 2δ of one another, so at most d x can be charged from there. -/
theorem two_group_spacing (I : Finset ι) (f : ι → ℝ) (δ : ℝ)
    (P : ι → Prop) [DecidablePred P] :
    (closeOrdinatePairs I f δ).card ≤
      4 * ((closeOrdinatePairs (I.filter P) f (2*δ)).card +
        (closeOrdinatePairs (I.filter fun x => ¬P x) f (2*δ)).card) := by
  let group (x : ι) := if P x then I.filter P else I.filter fun y => ¬P y
  let d (x : ι) := ((group x).filter fun y => |f x - f y| ≤ 2*δ).card
  let R (x y : ι) := |f x - f y| ≤ δ ∧ d y ≤ d x
  have rows (x : ι) : (I.filter (R x)).card ≤ 2*d x := by
    have part (Q : ι → Prop) [DecidablePred Q] (eq : ∀ y, Q y → group y = I.filter Q) :
        ((I.filter (R x)).filter Q).card ≤ d x := by
      by_cases h : ((I.filter (R x)).filter Q).Nonempty
      · obtain ⟨y, hy⟩ := h
        obtain ⟨hy, qy⟩ := mem_filter.mp hy
        obtain ⟨_, xy, dy⟩ := mem_filter.mp hy
        refine le_trans ?_ dy
        apply card_le_card
        intro z hz
        obtain ⟨hz, qz⟩ := mem_filter.mp hz
        obtain ⟨iz, xz, _⟩ := mem_filter.mp hz
        apply mem_filter.mpr
        rw [eq y qy, two_mul]
        exact ⟨mem_filter.mpr ⟨iz, qz⟩, (abs_sub_le _ (f x) _).trans
          (add_le_add ((abs_sub_comm ..).trans_le xy) xz)⟩
      · rw [not_nonempty_iff_eq_empty.mp h, card_empty]
        exact Nat.zero_le _
    rw [← card_filter_add_card_filter_not P, two_mul]
    exact add_le_add (part P fun y hy => ite_eq_left hy)
      (part (fun y => ¬P y) fun y hy => ite_eq_right hy)
  have total : ∑ x ∈ I, d x =
      (closeOrdinatePairs (I.filter P) f (2*δ)).card +
        (closeOrdinatePairs (I.filter fun x => ¬P x) f (2*δ)).card := by
    rw [← sum_filter_add_sum_filter_not I P, ← sum_close_rows, ← sum_close_rows]
    exact congrArg₂ (· + ·)
      (sum_congr rfl fun x hx => by simp only [d, group, ite_eq_left (mem_filter.mp hx).2])
      (sum_congr rfl fun x hx => by simp only [d, group, ite_eq_right (mem_filter.mp hx).2])
  let E (x y : ι) : ℕ := if R x y then 1 else 0
  have bound : (∑ x ∈ I, ∑ y ∈ I, E x y) ≤ 2 * ∑ x ∈ I, d x := by
    rw [Finset.mul_sum]
    refine sum_le_sum fun x _ => ?_
    simpa only [card_filter] using rows x
  rw [← total, closeOrdinatePairs, card_filter, sum_product]
  calc
    _ ≤ ∑ x ∈ I, ∑ y ∈ I, (E x y + E y x) := by
      refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
      change (if |f x - f y| ≤ δ then 1 else 0) ≤ _
      split_ifs with h
      · rcases le_total (d y) (d x) with h' | h'
        · exact le_add_right (ge_of_eq (ite_eq_left (show R x y from ⟨h, h'⟩)))
        · exact le_add_left (ge_of_eq (ite_eq_left (show R y x from
            ⟨(abs_sub_comm ..).trans_le h, h'⟩)))
      · exact Nat.zero_le _
    _ ≤ _ := by
      simp only [sum_add_distrib]
      rw [sum_comm (f := fun x y => E y x)]
      omega

end GaussCircle.Dual.Pair
