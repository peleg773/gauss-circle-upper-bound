/-
Adapted from Marcin Bartosiak's gauss-circle-23-74 (Apache-2.0).
Modified for this project (module paths and Lean version). See PROVENANCE.md.
-/
module
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

set_option maxHeartbeats 2000000
@[expose] public section
noncomputable section
namespace ShortShift.Bridge
/-- Inclusive spatial clip and right-open harmonic range. -/ structure Block where
  M : ℕ
  H : ℕ
  stop : ℕ
  a : ℕ
  b : ℕ
/-- Four choices of shifted reciprocal phase. -/ inductive Phase
  | denominatorPlus | denominatorMinus | translatedPlus | translatedMinus
  deriving DecidableEq
/-- Phase at the integer site n for squared radius T. -/ def Phase.value (f : Phase) (T : ℝ) (n : ℕ) : ℝ :=
  match f with
  | .denominatorPlus => T / (4 * n + 1)
  | .denominatorMinus => T / (4 * n - 1)
  | .translatedPlus => T / (4 * n) + 1/4
  | .translatedMinus => T / (4 * n) - 1/4
/-- Dyadic size, harmonic cutoff and clipping conditions at exponent θ. -/
def Block.valid (b : Block) (T θ : ℝ) : Prop := 1 ≤ b.M ∧ (b.M : ℝ) ≤ Real.sqrt T ∧ 2 * T ^ θ ≤ b.M ∧
  1 ≤ b.H ∧ b.H ≤ ⌊(b.M : ℝ) * T ^ (-θ)⌋₊ ∧ b.H ≤ b.stop ∧ b.stop ≤ 2*b.H ∧ b.stop ≤ ⌊(b.M : ℝ) * T ^ (-θ)⌋₊ + 1 ∧
  b.M ≤ b.a ∧ b.b ≤ 2*b.M

end ShortShift.Bridge
