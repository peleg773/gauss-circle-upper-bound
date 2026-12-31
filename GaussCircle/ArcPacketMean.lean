module

public import GaussCircle.ArcTorus
import Mathlib.MeasureTheory.Integral.Prod

/-! Averaging a weighted inequality over the two horizontal periods. -/

@[expose] public noncomputable section
namespace GaussCircle.Arc.Horizontal.Plane
open MeasureTheory

theorem average {w f g : ℝ × ℝ → ℝ} {A : ℝ}
    (hw : Integrable w volume) (hp : 0 < ∫ x, w x)
    (cf : Continuous f) (cg : Continuous g)
    (bf : ∃ B : ℝ, ∀ x, ‖f x‖ ≤ B) (bg : ∃ B : ℝ, ∀ x, ‖g x‖ ≤ B)
    (sf : ∀ x, mean (fun y => f (y+x)) = mean f)
    (sg : ∀ x, mean (fun y => g (y+x)) = mean g)
    (h : ∀ y, (∫ x, w x * f (y+x)) ≤ A * ∫ x, w x * g (y+x)) :
    mean f ≤ A * mean g := by
  let μ := volume.restrict (Period ×ˢ Period)
  let : IsFiniteMeasure μ :=
    isFiniteMeasure_restrict.mpr (isCompact_Icc.prod isCompact_Icc).measure_ne_top
  have torus {u : ℝ × ℝ → ℝ} (cu : Continuous u) : (∫ y, u y ∂μ) = mean u := by
    unfold μ
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    apply integral_prod_symm
    rw [Measure.prod_restrict]
    exact cu.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have weighted {u : ℝ × ℝ → ℝ} (cu : Continuous u) (bu : ∃ B : ℝ, ∀ x, ‖u x‖ ≤ B)
      (su : ∀ x, mean (fun y => u (y+x)) = mean u) :
      Integrable (fun y => ∫ x, w x * u (y+x)) μ ∧
      (∫ y, (∫ x, w x * u (y+x)) ∂μ) = (∫ x, w x) * mean u := by
    obtain ⟨B, bound⟩ := bu
    have hi : Integrable (fun z : (ℝ × ℝ) × (ℝ × ℝ) => w z.2 * u (z.1+z.2))
        (μ.prod volume) := by
      refine ((hw.comp_snd μ).mul_const B).mono (hw.aestronglyMeasurable.comp_snd.mul
        (cu.comp (continuous_fst.add continuous_snd)).aestronglyMeasurable) ?_
      filter_upwards with z
      rw [norm_mul, norm_mul]
      exact mul_le_mul_of_nonneg_left ((bound _).trans (le_abs_self B)) (_root_.norm_nonneg _)
    have shift (x : ℝ × ℝ) : (∫ y, u (y+x) ∂μ) = mean u :=
      (torus (cu.comp (continuous_id.add (continuous_const (y := x))))).trans (su x)
    refine ⟨hi.integral_prod_left, ?_⟩
    rw [integral_integral_swap (f := fun y x => w x * u (y+x)) hi]
    simp_rw [integral_const_mul, shift, integral_mul_const]
  obtain ⟨hf, ef⟩ := weighted cf bf sf
  obtain ⟨hg, eg⟩ := weighted cg bg sg
  have havg := integral_mono hf (hg.const_mul A) h
  rw [integral_const_mul, ef, eg, mul_left_comm A] at havg
  exact le_of_mul_le_mul_left havg hp

end GaussCircle.Arc.Horizontal.Plane
