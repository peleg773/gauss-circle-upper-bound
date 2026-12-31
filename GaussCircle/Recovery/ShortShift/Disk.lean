/-
Adapted from Marcin Bartosiak's gauss-circle-23-74 (Apache-2.0).
Modified for this project (module paths and Lean version). See PROVENANCE.md.
-/
module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Int.Interval
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

set_option maxHeartbeats 2000000
@[expose] public section
noncomputable section
namespace ShortShift
open Finset

/-- Literal closed disk at a real squared radius, in Cartesian lattice coordinates. -/
def closedCount (T : ℝ) : ℕ :=
  Nat.card {z : ℤ × ℤ // (z.1 : ℝ)^2 + (z.2 : ℝ)^2 ≤ T}

/-- The integer definition used in CommonPrime.PrimeRisk, with no imported project axioms. -/
def integerCount (q : ℕ) : ℕ :=
  Nat.card {z : ℤ × ℤ // z.1^2 + z.2^2 ≤ (q : ℤ)}

def discrepancy (T : ℝ) : ℝ := (closedCount T : ℝ) - Real.pi * T

theorem closedCount_floor (T : ℝ) (hT : 0 ≤ T) : closedCount T = integerCount ⌊T⌋₊ := by
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro z
  rw [Int.natCast_floor_eq_floor hT, Int.le_floor]
  push_cast
  rfl

theorem discrepancy_floor (T : ℝ) (hT : 0 ≤ T) :
    discrepancy T = (integerCount ⌊T⌋₊ : ℝ) - Real.pi * T := by
  rw [discrepancy, closedCount_floor T hT]

private def diskFinset (q : ℕ) : Finset (ℤ × ℤ) :=
  (((Icc (-(q : ℤ)) q) ×ˢ (Icc (-(q : ℤ)) q))).filter (fun z ↦ z.1^2 + z.2^2 ≤ (q : ℤ))

private theorem mem_diskFinset (q : ℕ) (z : ℤ × ℤ) :
    z ∈ diskFinset q ↔ z.1^2 + z.2^2 ≤ (q : ℤ) := by
  simp only [diskFinset, mem_filter, mem_product, mem_Icc, and_iff_right_iff_imp]
  intro hz
  have bound (x : ℤ) : x ≤ x^2 ∧ -x ≤ x^2 := by
    have h₁ : 0 ≤ x*(x-1) := by
      rcases le_or_gt x 0 with h | h
      · exact mul_nonneg_of_nonpos_of_nonpos h (by omega)
      · exact mul_nonneg (by omega) (by omega)
    have h₂ : 0 ≤ x*(x+1) := by
      rcases le_or_gt 0 x with h | h
      · exact mul_nonneg h (by omega)
      · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    constructor <;> nlinarith
  have := bound z.1
  have := bound z.2
  constructor <;> constructor <;> nlinarith [sq_nonneg z.1, sq_nonneg z.2]

private theorem integerCount_eq_card (q : ℕ) : integerCount q = (diskFinset q).card := by
  unfold integerCount
  rw [← Nat.card_eq_finsetCard]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun z ↦ (mem_diskFinset q z).symm)

def shellCount (n : ℕ) : ℕ := Nat.card {z : ℤ × ℤ // z.1^2 + z.2^2 = (n:ℤ)}

/-- Every point on the circumference appears at equality, for every integer shell. -/
theorem shell_jump (q : ℕ) : closedCount (q+1) = closedCount q + shellCount (q+1) := by
  let t := diskFinset (q+1)
  let P (z : ℤ × ℤ) := z.1^2+z.2^2 ≤ (q:ℤ)
  have he : t.filter P = diskFinset q := by
    ext z
    simp only [t,mem_filter,mem_diskFinset,P,Nat.cast_add,Nat.cast_one]
    omega
  have hs : (t.filter (fun z ↦ ¬ P z)).card = shellCount (q+1) := by
    rw [← Nat.card_eq_finsetCard]
    apply Nat.card_congr
    apply Equiv.subtypeEquivRight
    intro z
    simp only [t,mem_filter,mem_diskFinset,P,Nat.cast_add,Nat.cast_one]
    omega
  have hj := Finset.card_filter_add_card_filter_not (s := t) P
  rw [he,hs] at hj
  have h (n : ℕ) : closedCount n = (diskFinset n).card := by
    rw [closedCount_floor _ (by positivity), Nat.floor_natCast, integerCount_eq_card]
  change closedCount ((q:ℝ)+1) = _
  rw [← Nat.cast_add_one,h,h]
  exact hj.symm

theorem origin_count : closedCount 0 = 1 := by
  rw [closedCount_floor 0 le_rfl, Nat.floor_zero, integerCount_eq_card]
  decide +kernel

/-- At the first nonzero shell four axial points enter the closed disk. -/
theorem first_shell : closedCount (1/2) = 1 ∧ closedCount 1 = 5 ∧ closedCount (3/2) = 5 := by
  have h (T : ℝ) (hT : 0 ≤ T) := (closedCount_floor T hT).trans (integerCount_eq_card _)
  rw [h _ (by norm_num), h 1 (by norm_num), h (3/2) (by norm_num)]
  have h₀ : ⌊(1/2 : ℝ)⌋₊ = 0 := (Nat.floor_eq_iff (by norm_num)).2 (by norm_num)
  have h₁ : ⌊(3/2 : ℝ)⌋₊ = 1 := (Nat.floor_eq_iff (by norm_num)).2 (by norm_num)
  rw [h₀,h₁,Nat.floor_one]
  decide +kernel

end ShortShift
