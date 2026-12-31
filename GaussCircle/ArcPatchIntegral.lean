module

public import GaussCircle.ArcPatchMoment
public import GaussCircle.ArcMeasurable
import Mathlib.MeasureTheory.Integral.Prod

/-! Integrability of both moments in Lemma 7, including the dependence
of the family of cuts on the vertical offset. These facts hold for any
finite patch and do not require a priori regularity of its symbol. -/
set_option maxHeartbeats 1400000
@[expose] public noncomputable section
namespace GaussCircle.Arc.Horizontal.Patch
open MeasureTheory Set CommonPrime
open scoped Classical

variable (P : Patch)

theorem plain_integrable : IntegrableOn P.plain P.Q := by
  have h := P.polynomial_integrable
  unfold base at h
  unfold IntegrableOn
  simpa only [horizontal_integral] using h.integral_prod_left

def cutValue (z : Domain) :=
  (cuts P.S (P.phaseOffset z.1)).maximal (P.amplitude z.1)
    (z.2.2-z.2.1*P.phaseOffset z.1) z.2.1

theorem cutValue_integrable : Integrable (fun z => P.cutValue z ^ 10) P.base := by
  let : IsFiniteMeasure (volume.restrict P.Q) :=
    isFiniteMeasure_restrict.mpr isCompact_Icc.measure_ne_top
  have me : Measurable P.cutValue := by
    unfold cutValue
    apply measurable_maximal
    · unfold phaseOffset
      fun_prop
    · unfold phaseOffset
      fun_prop
    · fun_prop
    · intro p
      unfold amplitude osc
      fun_prop
  let R := ∑ p ∈ P.S, ‖P.symbol (P.radialCoord p,P.slopeCoord p)‖
  have bound (z : Domain) : P.cutValue z ≤ R := by
    obtain ⟨K,I,J,e⟩ := cuts_attained P.S (P.phaseOffset z.1) (P.amplitude z.1)
      (z.2.2-z.2.1*P.phaseOffset z.1) z.2.1
    rw [cutValue,e,poly]
    refine (norm_sum_le _ _).trans ?_
    simp only [term,amplitude,norm_mul,osc_norm,mul_one]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      ((Finset.filter_subset ..).trans (Finset.filter_subset ..)) (fun _ _ _ => _root_.norm_nonneg _)
  unfold base
  exact (integrable_const (R^10)).mono_nonneg (me.pow_const _).aestronglyMeasurable
    (Filter.Eventually.of_forall fun _ => by positivity)
    (Filter.Eventually.of_forall fun z => pow_le_pow_left₀ (Family.nonneg ..) (bound z) _)

theorem cut_horizontal (y : ℝ × ℝ) :
    (∫ x, P.cutValue (y,x)^10 ∂unit.prod unit) = P.maximal y := by
  refine integral_prod _ ?_
  rw [unit,Measure.prod_restrict]
  have hc : Continuous (fun x : ℝ × ℝ => P.cutValue (y,x)^10) :=
    (((cuts P.S (P.phaseOffset y)).cont (P.amplitude y)).comp
      (show Continuous (fun x : ℝ × ℝ => (x.2-x.1*P.phaseOffset y,x.1)) by fun_prop)).pow 10
  exact hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)

theorem maximal_integrable : IntegrableOn P.maximal P.Q := by
  have h := P.cutValue_integrable
  unfold base at h
  unfold IntegrableOn
  simpa only [cut_horizontal] using h.integral_prod_left

/-- The maximal norm is controlled by the uncut norm of exactly
the same patch and symbol. -/
theorem remove_cuts {C T W Y t B : ℝ} (cp : 0 < C) (dir : Directional C)
    (hw : 0 < W) (g : P.Regular T W Y t B) :
    P.size W P.maximal ≤ cutLoss C P.height P.S.card * P.size W P.plain := by
  let A := cutLoss C P.height P.S.card
  have ap : 0 ≤ A := P.cutLoss_nonneg cp
  have h (y : ℝ × ℝ) (hy : y ∈ P.Q) : P.maximal y ≤ A^10 * P.plain y :=
    all_cuts cp dir g.hpos (g.vertical y hy).2.2.1 (g.vertical y hy).2.2.2
      g.bounds (fun p hp => ((g.sites p).mp hp).1) (P.amplitude y)
  have int := setIntegral_mono_on P.maximal_integrable (P.plain_integrable.const_mul (A^10))
    measurableSet_Icc h
  rw [integral_const_mul] at int
  have nn : 0 ≤ ∫ y in P.Q, P.maximal y := by
    unfold maximal mean
    exact integral_nonneg fun _ => integral_nonneg fun _ => integral_nonneg fun _ => by positivity
  have nn' : 0 ≤ ∫ y in P.Q, P.plain y := integral_nonneg fun _ => whole_nonneg ..
  refine (div_le_div_of_nonneg_right (Real.rpow_le_rpow (div_nonneg nn measureReal_nonneg)
    (div_le_div_of_nonneg_right int measureReal_nonneg) (by norm_num : (0:ℝ) ≤ 1/10)) hw.le).trans_eq ?_
  rw [mul_div_assoc,Real.mul_rpow (by positivity) (div_nonneg nn' measureReal_nonneg),
    ← Real.rpow_natCast_mul ap,show (↑(10:ℕ):ℝ)*(1/10) = 1 by norm_num,
    Real.rpow_one,mul_div_assoc]
  rfl

end GaussCircle.Arc.Horizontal.Patch
