/-
Adapted from Marcin Bartosiak's gauss-circle-23-74 (Apache-2.0).
Modified for this project (module paths and Lean version). See PROVENANCE.md.
-/
module

public import GaussCircle.Recovery.ShortShift.Disk
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Tactic.Positivity
public import GaussCircle.Recovery.DiskModel

set_option maxHeartbeats 2000000
@[expose] public section

noncomputable section
namespace ShortShift.Bridge
open Finset Set

def prefixNorm (f : Phase) (T : ℝ) (b : Block) : ℝ :=
  ‖∑ j ∈ Finset.Ico b.H b.stop, ∑ n ∈ Finset.Icc b.a b.b,
      Complex.exp (((2 * Real.pi * j * f.value T n : ℝ) : ℂ) * Complex.I)‖ / b.H

/-- At fixed T, B majorizes every retained normalized harmonic prefix.
This estimate includes the short lengths, the constant term of Fourier approximation
and the dyadic/partial-summation losses. -/
def FourierRecovery (θ : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ A : ℝ, 0 < A ∧
    ∀ T : ℝ, 1 ≤ T → ∀ B : ℝ, 0 ≤ B →
      (∀ (f : Phase) (b : Block), b.valid T θ → prefixNorm f T b ≤ B) →
      |discrepancy T| ≤ A * T ^ δ * (T ^ θ + B)

end ShortShift.Bridge
