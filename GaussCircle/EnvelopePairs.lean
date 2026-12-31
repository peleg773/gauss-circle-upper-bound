module

public import GaussCircle.EnvelopeIntegral
public import Mathlib.MeasureTheory.Function.L2Space

/-! Site pairs in (28)–(29). The input on Fourier support
is vanishing of the averaged correlations outside the allowed
integer labels. On a single ray only the zero label survives. -/
@[expose] public noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace
namespace GaussCircle.Envelope

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {F : α → ℂ}

/-- Complex site contributions before integration, with each
site indexed by its own pair (ℓ,h). -/
structure Sites (μ : Measure α) (F : α → ℂ) where
  points : Finset (ℤ × ℤ)
  term : (ℤ × ℤ) → α → ℂ
  meas : ∀ i ∈ points, AEStronglyMeasurable (term i) μ
  amplitude : ∀ i ∈ points, ∀ z, ‖term i z‖ ≤ 1
  sum : ∀ z, F z = ∑ i ∈ points, term i z

namespace Sites

variable (A : Sites μ F)

def supports (labels : Finset (ℤ × ℤ)) : Prop :=
  ∀ i ∈ A.points, ∀ j ∈ A.points, i - j ∉ labels →
    (∫ z, ⟪A.term i z, A.term j z⟫ ∂μ) = 0

theorem pointwise (z : α) : ‖F z‖ ≤ (A.points.card : ℝ) := by
  rw [A.sum z]
  refine (norm_sum_le _ _).trans ?_
  simpa only [nsmul_eq_mul, mul_one] using Finset.sum_le_card_nsmul A.points
    (fun i => ‖A.term i z‖) 1 (fun i hi => A.amplitude i hi z)

variable [IsProbabilityMeasure μ]
include A

theorem integrable : Integrable F μ := by
  rw [show F = fun z => ∑ i ∈ A.points, A.term i z from funext A.sum]
  exact integrable_finsetSum _ fun i hi => (integrable_const (1:ℝ)).mono' (A.meas i hi)
    (Filter.Eventually.of_forall (A.amplitude i hi))

theorem square_integrable : Integrable (fun z => ‖F z‖ ^ 2) μ := by
  exact (integrable_const ((A.points.card : ℝ) ^ 2)).mono_nonneg
    (A.integrable.aestronglyMeasurable.norm.pow 2)
    (Filter.Eventually.of_forall fun z => sq_nonneg _) (Filter.Eventually.of_forall fun z =>
      pow_le_pow_left₀ (norm_nonneg _) (A.pointwise z) _)

/-- For each fixed site the possible partners inject into the
integer rectangle by subtraction. This yields (29) directly. -/
theorem rectangle {labels : Finset (ℤ × ℤ)} (hs : A.supports labels) :
    moment μ F 2 ≤ (A.points.card : ℝ) * labels.card := by
  let pair := fun i j z => ⟪A.term i z, A.term j z⟫
  have hp (i) (hi : i ∈ A.points) (j) (hj : j ∈ A.points) (z : α) :
      ‖pair i j z‖ ≤ 1 := by
    unfold pair
    refine (norm_inner_le_norm _ _).trans ?_
    exact (mul_le_mul (A.amplitude i hi z) (A.amplitude j hj z) (norm_nonneg _) zero_le_one).trans_eq
      (one_mul _)
  have hi (i) (hi : i ∈ A.points) (j) (hj : j ∈ A.points) : Integrable (pair i j) μ :=
    (integrable_const (1:ℝ)).mono' ((A.meas i hi).inner (A.meas j hj))
      (Filter.Eventually.of_forall (hp i hi j hj))
  have hx (z : α) : ‖F z‖ ^ 2 = ∑ i ∈ A.points, ∑ j ∈ A.points, pair i j z := by
    rw [← real_inner_self_eq_norm_sq, A.sum z, sum_inner]
    simp only [inner_sum, pair]
  unfold moment
  simp_rw [hx]
  rw [integral_finsetSum _ (fun i hi' => integrable_finsetSum _ (hi i hi'))]
  refine (Finset.sum_le_card_nsmul _ _ (labels.card : ℝ) ?_).trans_eq (nsmul_eq_mul _ _)
  intro i hi'
  rw [integral_finsetSum _ (hi i hi')]
  let S := A.points.filter (fun j => i - j ∈ labels)
  have hc : S.card ≤ labels.card :=
    Finset.card_le_card_of_injOn (fun j => i-j)
      (fun _ hj => (Finset.mem_filter.mp hj).2) sub_right_injective.injOn
  have hf : (∑ j ∈ S, ∫ z, pair i j z ∂μ) = ∑ j ∈ A.points, ∫ z, pair i j z ∂μ :=
    Finset.sum_filter_of_ne fun j hj hne => Classical.byContradiction fun hnot => hne (hs i hi' j hj hnot)
  rw [← hf]
  refine (Finset.sum_le_card_nsmul _ _ 1 ?_).trans ?_
  · intro j hj
    have hj' := (Finset.mem_filter.mp hj).1
    calc
      _ ≤ ∫ _ : α, (1:ℝ) ∂μ := by
        apply integral_mono (hi i hi' j hj') (integrable_const _)
        intro z
        exact (le_abs_self _).trans (hp i hi' j hj' z)
      _ = _ := by simp
  · rw [nsmul_eq_mul, mul_one]
    exact_mod_cast hc

theorem orthogonal (ho : ∀ i ∈ A.points, ∀ j ∈ A.points, i ≠ j →
    (∫ z, ⟪A.term i z, A.term j z⟫ ∂μ) = 0) :
    moment μ F 2 ≤ (A.points.card : ℝ) := by
  have hs : A.supports {0} := by
    intro i hi j hj h
    exact ho i hi j hj (fun he => h (by simp [he]))
  simpa using A.rectangle hs

end Sites
end GaussCircle.Envelope
