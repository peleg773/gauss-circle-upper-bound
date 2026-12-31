module

public import GaussCircle.ArcPatchIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod

/-! The cut moment on a chart with a wide ω interval. Integrating in α
removes the shear, so the resulting function of ω has period one. -/
set_option maxHeartbeats 1400000
@[expose] public noncomputable section
namespace GaussCircle.Arc.Horizontal.Patch
open MeasureTheory Set Real CommonPrime
open scoped Classical

private theorem wide_period {f : ℝ → ℝ} (hc : Continuous f) (hp : Function.Periodic f 1)
    (hn : ∀ x, 0 ≤ f x) (D : ℝ) (hd : 1 ≤ D) :
    (∫ x in Icc (-D) D, f x) ≤ (2*D+2) * ∫ x in Period, f x := by
  let n := ⌈D⌉
  have dn : D ≤ (n:ℝ) := Int.le_ceil D
  have np : -(n:ℝ) ≤ n := by linarith
  calc
    _ ≤ ∫ x in Icc (-(n:ℝ)) n, f x :=
      setIntegral_mono_set (hc.continuousOn.integrableOn_compact isCompact_Icc)
        (Filter.Eventually.of_forall hn)
        (Filter.Eventually.of_forall fun _ hx => Icc_subset_Icc (neg_le_neg dn) dn hx)
    _ = 2*(n:ℝ) * ∫ x in Period, f x := by
      have e := hp.intervalIntegral_add_zsmul_eq (2*n) (-(n:ℝ))
        (fun a b => hc.intervalIntegrable a b)
      rw [hp.intervalIntegral_add_eq _ 0, zero_add, zsmul_eq_mul, zsmul_eq_mul,
        Int.cast_mul, Int.cast_ofNat, mul_one, show -(n:ℝ) + 2*n = n by ring] at e
      rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le np, ← intervalIntegral.integral_of_le zero_le_one]
      exact e
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [Int.ceil_lt_add_one D])
      (integral_nonneg hn)

variable (P : Patch)

/-- The bound by the sum of the absolute coefficients holds uniformly
on every bounded chart, even as the cuts change with the vertical offset. -/
theorem wide_integrable (D : ℝ) :
    IntegrableOn (fun z => P.cutValue z ^ 10) (P.Q ×ˢ (Icc (-D) D ×ˢ Period)) := by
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
  refine IntegrableOn.of_bound (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).measure_lt_top
    (me.pow_const _).aestronglyMeasurable (R^10) (Filter.Eventually.of_forall fun z => ?_)
  have hz : 0 ≤ P.cutValue z := Family.nonneg ..
  rw [norm_pow, Real.norm_of_nonneg hz]
  refine pow_le_pow_left₀ hz ?_ _
  obtain ⟨K,I,J,e⟩ := cuts_attained P.S (P.phaseOffset z.1) (P.amplitude z.1)
    (z.2.2-z.2.1*P.phaseOffset z.1) z.2.1
  rw [cutValue,e,poly]
  refine (norm_sum_le _ _).trans ?_
  simp only [term,amplitude,norm_mul,osc_norm,mul_one]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    ((Finset.filter_subset ..).trans (Finset.filter_subset ..)) (fun _ _ _ => _root_.norm_nonneg _)

private theorem wide_horizontal (y : ℝ × ℝ) (D : ℝ) (hd : 1 ≤ D) :
    (∫ x in Icc (-D) D ×ˢ Period, P.cutValue (y,x)^10) ≤ (2*D+2) * P.maximal y := by
  let F := cuts P.S (P.phaseOffset y)
  let c := P.amplitude y
  let f (ω : ℝ) := ∫ α in Period, (F.maximal c α ω)^10
  have shift (ω : ℝ) : (∫ α in Period, P.cutValue (y,ω,α)^10) = f ω := by
    exact shift_period (f := fun α => (F.maximal c α ω)^10)
      (fun α => by simp only [(F.periodic c α ω).1]) (-(ω*P.phaseOffset y))
  have hp : Function.Periodic f 1 := fun ω => by
    simp only [f, (fun α => (F.periodic c α ω).2)]
  have hc : Continuous (fun x : ℝ × ℝ => P.cutValue (y,x)^10) :=
    ((F.cont c).comp (show Continuous (fun x : ℝ × ℝ => (x.2-x.1*P.phaseOffset y,x.1))
      by fun_prop)).pow 10
  have hi (s : Set ℝ) (hs : IsCompact s) :
      (∫ x in s ×ˢ Period, P.cutValue (y,x)^10) = ∫ ω in s, f ω := by
    rw [Measure.volume_eq_prod, setIntegral_prod _ (hc.continuousOn.integrableOn_compact
      (hs.prod isCompact_Icc))]
    simp only [shift]
  rw [← P.cut_horizontal y, unit, Measure.prod_restrict, ← Measure.volume_eq_prod,
    hi _ isCompact_Icc, hi _ isCompact_Icc]
  exact wide_period (cont_inner ((F.cont c).pow 10)) hp
    (fun ω => integral_nonneg fun α => pow_nonneg (F.nonneg c α ω) _) D hd

/-- Comparison of the wide chart integral with the original maximal moment. -/
theorem wide_integral (D : ℝ) (hd : 1 ≤ D) :
    (∫ z in P.Q ×ˢ (Icc (-D) D ×ˢ Period), P.cutValue z ^ 10) ≤
      (2*D+2) * ∫ y in P.Q, P.maximal y := by
  have hi := P.wide_integrable D
  rw [Measure.volume_eq_prod, setIntegral_prod _ hi, ← integral_const_mul]
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hi
  exact integral_mono hi.integral_prod_left (P.maximal_integrable.const_mul _)
    (fun y => P.wide_horizontal y D hd)

end GaussCircle.Arc.Horizontal.Patch
