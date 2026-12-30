module

public import GaussCircle.Coverage
public import GaussCircle.Disk

/-! Separating the two open analytic obligations from the proved implication.
Every constant is chosen before the radius, block, and prefix. -/
@[expose] public noncomputable section
namespace GaussCircle

/-- Section 1 stated with an arbitrary common upper bound B on the blocks.
This avoids choosing a maximizer for a supremum over real parameters. -/
def ReciprocalReduction : Prop :=
  ∀ η : ℝ, 0 < η → ∃ A : ℝ, 0 < A ∧
    ∀ T : ℝ, 4 ≤ T → ∀ B : ℝ, 0 ≤ B → (∀ b : Block T, b.S ≤ B) →
      |error T| ≤ A * T ^ η * (T ^ θ + B)

/-- The unresolved estimates for the actual sums (1), indexed by their
respective hypotheses and powers in §7. See Branch for the full list. -/
def AnalyticEstimates : Prop :=
  ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 < C ∧
    ∀ T : ℝ, 4 ≤ T → ∀ (b : Block T) (a : ℝ), Branch b.p b.m a →
      b.S ≤ C * T ^ (a + η)

theorem uniform_blocks (est : AnalyticEstimates) (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 4 ≤ T → ∀ b : Block T, b.S ≤ C * T ^ (θ + η) := by
  obtain ⟨C, hC, hc⟩ := est η hη
  refine ⟨C, hC, fun T hT b => ?_⟩
  obtain ⟨hm, hp, hh⟩ := b.parameters hT
  obtain ⟨a, branch, ha⟩ := coverage hm hp hh
  exact (hc T hT b a branch).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by linarith) (add_le_add_left ha η)) hC.le)

theorem squared_of_inputs (red : ReciprocalReduction) (est : AnalyticEstimates) :
    SquaredBound := by
  intro ε hε
  have hl : 0 < ε/2 := by linarith
  obtain ⟨A, hA, ha⟩ := red _ hl
  obtain ⟨C, hC, hc⟩ := uniform_blocks est _ hl
  refine ⟨A * (1+C), by positivity, fun T hT => ?_⟩
  have ht : 0 < T := by linarith
  have hpow : T ^ θ ≤ T ^ (θ + ε/2) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  calc
    |error T| ≤ A * T ^ (ε/2) * (T ^ θ + C * T ^ (θ + ε/2)) :=
      ha T hT _ (by positivity) (hc T hT)
    _ ≤ A * T ^ (ε/2) * (T ^ (θ + ε/2) + C * T ^ (θ + ε/2)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = A * (1+C) * T ^ (θ + ε) := by
      rw [show θ + ε = ε/2 + (θ + ε/2) by ring, Real.rpow_add ht (ε/2) (θ + ε/2)]
      ring

/-- Conditional version of Proposed Theorem 1. Both inputs are unproved. -/
theorem radius_of_inputs (red : ReciprocalReduction) (est : AnalyticEstimates) :
    RadiusBound :=
  squared_iff_radius.mp (squared_of_inputs red est)

end GaussCircle
