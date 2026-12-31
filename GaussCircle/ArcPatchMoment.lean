module

public import GaussCircle.ArcPatch
public import GaussCircle.EnvelopeAssembly
import Mathlib.MeasureTheory.Integral.Prod

/-! The uncut patch norm and the probability-space formulation of (5).
Coordinates are ordered as ((U,V),(x₂,x₁)) for iterated integration. -/
set_option maxHeartbeats 1400000
@[expose] public noncomputable section
namespace GaussCircle.Arc.Horizontal.Patch
open MeasureTheory Set Envelope CommonPrime
open scoped ENNReal

abbrev Domain := (ℝ × ℝ) × ℝ × ℝ

def unit : Measure ℝ := volume.restrict Period

variable (P : Patch)

def base : Measure Domain := (volume.restrict P.Q).prod (unit.prod unit)

def probability := (volume P.Q)⁻¹ • P.base

def polynomial (z : Domain) := poly P.S (P.amplitude z.1) z.2.2 z.2.1

theorem volume_pos {T W Y t B : ℝ} (bp : 0 < B) (yp : 0 < Y) (g : P.Regular T W Y t B) :
    0 < volume P.Q := by
  have u : 0 < P.high.1 - P.low.1 := lt_of_lt_of_le (by positivity : 0 < Y/B) g.widthU.1
  have v : 0 < P.high.2 - P.low.2 := lt_of_lt_of_le (by positivity : 0 < 1/B) g.widthV.1
  have e : P.Q = Icc P.low.1 P.high.1 ×ˢ Icc P.low.2 P.high.2 := by
    ext y
    simp only [Q,mem_Icc,mem_prod,Prod.le_def]
    tauto
  rw [e]
  change 0 < ((volume : Measure ℝ).prod volume) _
  rw [Measure.prod_prod,Real.volume_Icc,Real.volume_Icc]
  positivity

instance : IsFiniteMeasure unit := isFiniteMeasure_restrict.mpr isCompact_Icc.measure_ne_top

theorem prob (q : 0 < volume P.Q) : IsProbabilityMeasure P.probability := by
  have h : unit univ = 1 := by simp [unit,Period,Real.volume_Icc]
  apply IsProbabilityMeasure.mk
  rw [probability,Measure.smul_apply,smul_eq_mul,base,← univ_prod_univ,
    Measure.prod_prod,← univ_prod_univ,Measure.prod_prod,h,univ_prod_univ,Measure.restrict_apply_univ,
    mul_one,mul_one]
  exact ENNReal.inv_mul_cancel q.ne' isCompact_Icc.measure_ne_top

theorem polynomial_integrable : Integrable (fun z => ‖P.polynomial z‖^10) P.base := by
  let : IsFiniteMeasure (volume.restrict P.Q) :=
    isFiniteMeasure_restrict.mpr isCompact_Icc.measure_ne_top
  have me : Measurable P.polynomial := by
    unfold polynomial poly term amplitude osc
    fun_prop
  let R := ∑ p ∈ P.S, ‖P.symbol (P.radialCoord p,P.slopeCoord p)‖
  have bound (z : Domain) : ‖P.polynomial z‖ ≤ R := by
    unfold polynomial poly
    refine (norm_sum_le _ _).trans ?_
    simp only [term,amplitude,norm_mul,osc_norm,mul_one,R,le_refl]
  unfold base
  exact (integrable_const (R^10)).mono_nonneg (me.norm.pow_const _).aestronglyMeasurable
    (Filter.Eventually.of_forall fun _ => by positivity)
    (Filter.Eventually.of_forall fun z => pow_le_pow_left₀ (_root_.norm_nonneg _) (bound z) _)

theorem horizontal_integral (y : ℝ × ℝ) :
    (∫ x, ‖P.polynomial (y,x)‖^10 ∂unit.prod unit) = P.plain y := by
  refine integral_prod _ ?_
  rw [unit,Measure.prod_restrict]
  have hc : Continuous (fun x => ‖P.polynomial (y,x)‖^10) := by
    unfold polynomial poly term osc
    dsimp only
    fun_prop
  exact hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)

theorem norm_eq (W : ℝ) :
    P.size W P.plain = (moment P.probability P.polynomial 10)^(1/10:ℝ)/W := by
  unfold moment size probability
  rw [integral_smul_measure,base,integral_prod _ P.polynomial_integrable]
  simp only [horizontal_integral,ENNReal.toReal_inv,smul_eq_mul,measureReal_def,
    div_eq_mul_inv]
  rw [mul_comm (volume P.Q).toReal⁻¹]

/-- The conditional envelope theorem with the exact uncut polynomial
used by Lemma 7 and normalized Lebesgue measure on the patch. -/
theorem of_envelope {α ι κ : Type*} [MeasurableSpace α] [Fintype ι] [Fintype κ]
    {m : Moments ι} {W s τ η t : ℝ} {ν : Measure Domain}
    (q : 0 < volume P.Q) (sp : Spatial α κ m W s τ η) (scale : Scale W s τ η)
    (caps : Caps ν m W s τ η) (rays : Rays P.probability W τ η) (ht : t = W^τ)
    (sq : (moment P.probability P.polynomial 10)^(1/10:ℝ) ≤ W^η *
      (W*(m.total 0 10)^(1/10:ℝ) + ∑ r ∈ rays.groups, rays.group r)) :
    P.size W P.plain ≤ t*W^(momentLoss s/10 + 7*η) := by
  let := P.prob q
  rw [norm_eq]
  exact sp.proposition_two scale caps rays ht sq

end GaussCircle.Arc.Horizontal.Patch
