/-
Adapted from Marcin Bartosiak's gauss-circle-23-74 (Apache-2.0).
Modified for this project (module paths and Lean version). See PROVENANCE.md.
-/
module

public import Mathlib.NumberTheory.LegendreSymbol.ZModChar
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

set_option maxHeartbeats 2000000
@[expose] public section

noncomputable section
namespace ShortShift.Revision04.SharpFourier
open Finset

/-- Partial sum of the actual quadratic character on the positive integers. -/
def charPartial (m : ℕ) : ℤ :=
  ∑ j ∈ range m, ZMod.χ₄ ((j + 1 : ℕ) : ZMod 4)

theorem charPartial_floor (m : ℕ) :
    charPartial m = ((m : ℤ) + 3) / 4 - ((m : ℤ) + 1) / 4 := by
  induction m with
  | zero => norm_num [charPartial]
  | succ m ih =>
    change (∑ j ∈ range (m+1), ZMod.χ₄ ((j + 1 : ℕ) : ZMod 4)) = _
    rw [sum_range_succ]
    change charPartial m + ZMod.χ₄ ((m + 1 : ℕ) : ZMod 4) = _
    rw [ih, ZMod.χ₄_nat_eq_if_mod_four]
    push_cast
    split_ifs <;> omega

def saw (u : ℝ) : ℝ := u - (⌊u⌋ : ℤ) - 1/2

/-- The two translated phases on the other arm of the hyperbola.
The floor convention includes an integer at its right endpoint. -/
theorem translated_phases (u : ℝ) (hu : 0 ≤ u) :
    (charPartial ⌊u⌋₊ : ℝ) = 1/2 + saw (u/4+1/4) - saw (u/4-1/4) := by
  have hp : ⌊u/4+1/4⌋ = (⌊u⌋ + 1) / 4 := by
    rw [show u/4+1/4 = (u+1)/(4:ℕ) by push_cast; ring]
    rw [Int.floor_div_natCast, Int.floor_add_one]
    norm_num
  have hm : ⌊u/4-1/4⌋ = (⌊u⌋ - 1) / 4 := by
    rw [show u/4-1/4 = (u-1)/(4:ℕ) by push_cast; ring]
    rw [Int.floor_div_natCast, Int.floor_sub_one]
    norm_num
  have h : (⌊u⌋+3)/4 = (⌊u⌋-1)/4+1 := by omega
  rw [charPartial_floor, Int.natCast_floor_eq_floor hu, h]
  simp only [saw, hp, hm, Int.cast_sub, Int.cast_add, Int.cast_one]
  ring

/-- The boundary of the hyperbola uses inclusive inequalities on both arms. -/
theorem hyperbola_cover (X d j : ℕ) (h : d*j ≤ X) :
    d ≤ X.sqrt ∨ j ≤ X.sqrt := by
  by_contra! h'
  have hlarge := Nat.mul_le_mul h'.1 h'.2
  have hsmall := Nat.lt_succ_sqrt X
  omega

theorem hyperbola_square (X d j : ℕ) (hd : d ≤ X.sqrt) (hj : j ≤ X.sqrt) :
    d*j ≤ X := (Nat.mul_le_mul hd hj).trans (Nat.sqrt_le X)

/-- The exact identity behind the two arms and their common square. -/
theorem hyperbola_indicators (X d j : ℕ) :
    (if d*j ≤ X then (1:ℤ) else 0) =
      (if d ≤ X.sqrt ∧ d*j ≤ X then 1 else 0) +
      (if j ≤ X.sqrt ∧ d*j ≤ X then 1 else 0) -
      (if d ≤ X.sqrt ∧ j ≤ X.sqrt then 1 else 0) := by
  by_cases hp : d*j ≤ X
  · rcases hyperbola_cover X d j hp with hd | hj
    · by_cases hj : j ≤ X.sqrt <;> simp [hp,hd,hj]
    · by_cases hd : d ≤ X.sqrt <;> simp [hp,hd,hj]
  · have hs : ¬ (d ≤ X.sqrt ∧ j ≤ X.sqrt) := fun h ↦ hp (hyperbola_square X d j h.1 h.2)
    simp [hp,hs]

private theorem restrict_range (X k : ℕ) (h : k ≤ X) (f : ℕ → ℤ) :
    (∑ i ∈ range X, if i < k then f i else 0) = ∑ i ∈ range k, f i := by
  rw [← sum_filter]
  have he : (range X).filter (fun i ↦ i < k) = range k := by
    ext i
    simp only [mem_filter, mem_range]
    omega
  rw [he]

/-- Sum a complete arm in either orientation, with a weight on either site. -/
private theorem sum_arm (X k : ℕ) (hk : k ≤ X) (f g : ℕ → ℤ) :
    (∑ i ∈ range X, ∑ j ∈ range X,
      if i < k ∧ (i+1)*(j+1) ≤ X then f i * g j else 0) =
    ∑ i ∈ range k, f i * ∑ j ∈ range (X/(i+1)), g j := by
  calc
    _ = ∑ i ∈ range X, if i < k then f i * ∑ j ∈ range (X/(i+1)), g j else 0 := by
      apply sum_congr rfl
      intro i _
      by_cases hi : i < k
      · simp only [hi, true_and, ite_true]
        have test (j : ℕ) : (i+1)*(j+1) ≤ X ↔ j < X/(i+1) := by
          rw [mul_comm, ← Nat.le_div_iff_mul_le (by omega : 0 < i+1)]
          omega
        simp only [test]
        rw [restrict_range X _ (Nat.div_le_self ..), mul_sum]
      · simp [hi]
    _ = _ := restrict_range X k hk _

/-- Dirichlet's hyperbola decomposition with the character on its first site. -/
theorem character_hyperbola (X : ℕ) :
    (∑ i ∈ range X, ∑ j ∈ range X, if (i+1)*(j+1) ≤ X then
      ZMod.χ₄ ((i+1 : ℕ) : ZMod 4) else 0) =
      (∑ i ∈ range X.sqrt, ZMod.χ₄ ((i+1 : ℕ) : ZMod 4) * (X/(i+1) : ℕ)) +
      ∑ j ∈ range X.sqrt, (charPartial (X/(j+1)) - charPartial X.sqrt) := by
  let r := X.sqrt
  let c (i : ℕ) := ZMod.χ₄ ((i+1 : ℕ) : ZMod 4)
  let left (i j : ℕ) : ℤ := if i < r ∧ (i+1)*(j+1) ≤ X then c i else 0
  let right (i j : ℕ) : ℤ := if j < r ∧ (i+1)*(j+1) ≤ X then c i else 0
  let square (i j : ℕ) : ℤ := if i < r ∧ j < r then c i else 0
  have hr : r ≤ X := Nat.sqrt_le_self X
  have split (i j : ℕ) : (if (i+1)*(j+1) ≤ X then c i else 0) =
      left i j + right i j - square i j := by
    by_cases hp : (i+1)*(j+1) ≤ X
    · have hcov : i < r ∨ j < r := hyperbola_cover X (i+1) (j+1) hp
      rcases hcov with hi | hj
      · by_cases hj : j < r <;> simp [left,right,square,hp,hi,hj]
      · by_cases hi : i < r <;> simp [left,right,square,hp,hi,hj]
    · have hs : ¬ (i < r ∧ j < r) := fun h ↦ hp (hyperbola_square X _ _ h.1 h.2)
      simp [left,right,square,hp,hs]
  have hL : (∑ i ∈ range X, ∑ j ∈ range X, left i j) =
      ∑ i ∈ range r, c i * (X/(i+1) : ℕ) := by
    simpa [left] using sum_arm X r hr c (fun _ ↦ 1)
  have hR : (∑ i ∈ range X, ∑ j ∈ range X, right i j) =
      ∑ j ∈ range r, charPartial (X/(j+1)) := by
    rw [sum_comm]
    simpa [right,charPartial,c,Nat.mul_comm] using sum_arm X r hr (fun _ ↦ 1) c
  have hSq : (∑ i ∈ range X, ∑ j ∈ range X, square i j) =
      ∑ _ ∈ range r, charPartial r := by
    rw [sum_comm]
    calc
      _ = ∑ j ∈ range X, if j < r then charPartial r else 0 := by
        apply sum_congr rfl
        intro j _
        by_cases hj : j < r
        · simpa [square,hj,charPartial,c] using restrict_range X r hr c
        · simp [square,hj]
      _ = _ := restrict_range X r hr _
  change (∑ i ∈ range X, ∑ j ∈ range X, if (i+1)*(j+1) ≤ X then c i else 0) = _
  simp_rw [split, sum_sub_distrib, sum_add_distrib]
  rw [hL,hR,hSq]
  ring

end ShortShift.Revision04.SharpFourier
