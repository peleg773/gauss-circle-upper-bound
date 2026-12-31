/-
Adapted from Marcin Bartosiak's gauss-circle-23-74 (Apache-2.0).
Modified for this project (module paths and Lean version). See PROVENANCE.md.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.NumberTheory.LegendreSymbol.ZModChar
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

set_option maxHeartbeats 2000000
@[expose] public section

noncomputable section
namespace ShortShift.Revision04.CharacterTail
open Finset MeasureTheory intervalIntegral

def tail (n : ℕ) : ℝ := ∫ x : ℝ in 0..1, x^n/(1+x^2)

private theorem integrable_tail (n : ℕ) :
    IntervalIntegrable (fun x : ℝ ↦ x^n/(1+x^2)) volume 0 1 :=
  ((continuous_id.pow n).div (continuous_const.add (continuous_id.pow 2))
    (fun x ↦ by change 1 + x^2 ≠ 0; positivity)).intervalIntegrable ..

private theorem moment (n : ℕ) :
    (∫ x : ℝ in 0..1, x^n) = 1/((n:ℝ)+1) := by
  simp [integral_pow]

theorem tail_recurrence (n : ℕ) : tail n + tail (n+2) = 1/((n:ℝ)+1) := by
  unfold tail
  rw [← integral_add (integrable_tail n) (integrable_tail (n+2)), ← moment]
  apply integral_congr
  intro x _
  dsimp
  rw [pow_add]
  field_simp

/-- The remainder estimate keeps the endpoint correction which is needed
    before multiplying the truncated character series by the squared radius. -/
theorem tail_error (n : ℕ) :
    0 ≤ tail n - 1/(2*((n:ℝ)+1)) ∧
      tail n - 1/(2*((n:ℝ)+1)) ≤ 1/(((n:ℝ)+1)*((n:ℝ)+2)) := by
  let g (x : ℝ) := x^n/(1+x^2) - x^n/2
  have hi (k : ℕ) : IntervalIntegrable (fun x : ℝ ↦ x^k) volume 0 1 :=
    (continuous_id.pow k).intervalIntegrable ..
  have hhalf : IntervalIntegrable (fun x : ℝ ↦ x^n/2) volume 0 1 :=
    ((continuous_id.pow n).div_const 2).intervalIntegrable ..
  have hg : IntervalIntegrable g volume 0 1 :=
    (integrable_tail n).sub hhalf
  have value : tail n - 1/(2*((n:ℝ)+1)) = ∫ x : ℝ in 0..1, g x := by
    dsimp [g,tail]
    rw [integral_sub (integrable_tail n) hhalf,
      intervalIntegral.integral_div, moment]
    congr 1
    field_simp
  rw [value]
  have point (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) :
      0 ≤ g x ∧ g x ≤ x^n - x^(n+1) := by
    have hn : 0 ≤ x^n := pow_nonneg hx.1 _
    have hd : 0 < 1+x^2 := by positivity
    have h1 : x^2 ≤ 1 := by nlinarith [mul_nonneg hx.1 (sub_nonneg.mpr hx.2)]
    dsimp [g]
    rw [pow_succ x n]
    constructor
    · apply sub_nonneg.mpr
      apply (le_div_iff₀ hd).2
      nlinarith [mul_nonneg hn (sub_nonneg.mpr h1)]
    · apply sub_le_iff_le_add.mpr
      apply (div_le_iff₀ hd).2
      nlinarith [mul_nonneg hn (sq_nonneg (1-x)), mul_nonneg (mul_nonneg hn (sq_nonneg x))
        (sub_nonneg.mpr hx.2)]
  refine ⟨integral_nonneg (by norm_num) (fun x hx ↦ (point x hx).1),?_⟩
  calc
    _ ≤ ∫ x : ℝ in 0..1, x^n - x^(n+1) := integral_mono_on (by norm_num) hg
      (((continuous_id.pow n).sub (continuous_id.pow (n+1))).intervalIntegrable ..)
      (fun x hx ↦ (point x hx).2)
    _ = _ := by
      rw [integral_sub (hi n) (hi (n+1)), moment, moment]
      push_cast
      field_simp
      ring

/-- Finite parity-sensitive Leibniz tail with its sign at every stopping index. -/
theorem truncated_odd_reciprocals (k : ℕ) :
    Real.pi/4 - (∑ j ∈ range k, (-1:ℝ)^j/(2*j+1)) = (-1:ℝ)^k * tail (2*k) := by
  induction k with
  | zero => simp [tail, Real.arctan_one]
  | succ k ih =>
    have step := tail_recurrence (2*k)
    push_cast at step
    rw [sum_range_succ, Nat.mul_succ, pow_succ]
    linarith [show (-1:ℝ)^k * (tail (2*k) + tail (2*k+2)) =
      (-1:ℝ)^k/(2*k+1) by rw [step]; ring]

/-- Reindex the original character without smoothing or changing its cutoff. -/
theorem character_reindex (r : ℕ) :
    (∑ i ∈ range r, (ZMod.χ₄ ((i+1:ℕ) : ZMod 4) : ℝ)/(i+1)) =
      ∑ j ∈ range ((r+1)/2), (-1:ℝ)^j/(2*j+1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [sum_range_succ, ih]
    by_cases h : (r+1)%2 = 0
    · rw [show (r.succ+1)/2 = (r+1)/2 by omega, ZMod.χ₄_nat_eq_if_mod_four]
      simp [h]
    · have hodd : (r+1)%2 = 1 := by omega
      rw [show (r.succ+1)/2 = (r+1)/2+1 by omega, sum_range_succ,
        ZMod.χ₄_eq_neg_one_pow hodd]
      push_cast
      have hden : 2*(((r+1)/2:ℕ):ℝ)+1 = (r:ℝ)+1 := by
        exact_mod_cast (show 2*((r+1)/2)+1 = r+1 by omega)
      rw [hden]

theorem truncated_character (r : ℕ) :
    Real.pi/4 - (∑ i ∈ range r, (ZMod.χ₄ ((i+1:ℕ) : ZMod 4) : ℝ)/(i+1)) =
      (-1:ℝ)^((r+1)/2) * tail (2*((r+1)/2)) := by
  rw [character_reindex, truncated_odd_reciprocals]

end ShortShift.Revision04.CharacterTail
