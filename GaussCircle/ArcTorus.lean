module

public import GaussCircle.ArcHorizontal
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.MeanInequalitiesPow

/-! Two horizontal periods in Lemma 7. At fixed vertical coordinates
the shear of the first variable and both translations preserve the mean. -/
set_option maxHeartbeats 1200000
@[expose] public noncomputable section
namespace GaussCircle.Arc.Horizontal
open MeasureTheory Finset

abbrev Period := Set.Icc (0:ℝ) 1

def mean (f : ℝ × ℝ → ℝ) := ∫ y in Period, ∫ x in Period, f (x,y)

variable {f g : ℝ × ℝ → ℝ}

theorem cont_inner (cf : Continuous f) :
    Continuous (fun y => ∫ x in Period, f (x,y)) :=
  continuous_parametric_integral_of_continuous (f := fun y x => f (x,y))
    (cf.comp (continuous_snd.prodMk continuous_fst)) isCompact_Icc

theorem mean_mono (cf : Continuous f) (cg : Continuous g) (h : ∀ p, f p ≤ g p) :
    mean f ≤ mean g := by
  apply integral_mono ((cont_inner cf).continuousOn.integrableOn_compact isCompact_Icc)
    ((cont_inner cg).continuousOn.integrableOn_compact isCompact_Icc)
  intro y
  exact integral_mono
    ((cf.comp (continuous_id.prodMk (continuous_const (y:=y)))).continuousOn.integrableOn_compact
      isCompact_Icc)
    ((cg.comp (continuous_id.prodMk (continuous_const (y:=y)))).continuousOn.integrableOn_compact
      isCompact_Icc)
    (fun x => h (x,y))

theorem mean_mul (a : ℝ) (f : ℝ × ℝ → ℝ) :
    mean (fun p => a*f p) = a*mean f := by
  simp only [mean,integral_const_mul]

theorem mean_sum {ι : Type*} {s : Finset ι} {F : ι → ℝ × ℝ → ℝ}
    (hc : ∀ i ∈ s, Continuous (F i)) :
    mean (fun p => ∑ i ∈ s, F i p) = ∑ i ∈ s, mean (F i) := by
  have h (y : ℝ) : (∫ x in Period, ∑ i ∈ s, F i (x,y)) =
      ∑ i ∈ s, ∫ x in Period, F i (x,y) := by
    exact integral_finsetSum s fun i hi =>
      ((hc i hi).comp (continuous_id.prodMk (continuous_const (y:=y)))).continuousOn.integrableOn_compact
        isCompact_Icc
  simp only [mean,h]
  exact integral_finsetSum s fun i hi =>
    (cont_inner (hc i hi)).continuousOn.integrableOn_compact isCompact_Icc

theorem shift_period {f : ℝ → ℝ} (h : Function.Periodic f 1) (a : ℝ) :
    (∫ x in Period, f (x+a)) = ∫ x in Period, f x := by
  rw [integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one,← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_add_right,zero_add,add_comm (1:ℝ),h.intervalIntegral_add_eq _ 0,
    zero_add]

def Family.moment (P : Family) (c : Site → ℂ) :=
  mean fun p => (P.maximal c p.1 p.2)^10

theorem Family.moment_nonneg (P : Family) (c : Site → ℂ) : 0 ≤ P.moment c :=
  integral_nonneg fun _ => integral_nonneg fun _ => pow_nonneg (P.nonneg ..) _

theorem Family.shear (P : Family) (c : Site → ℂ) (v a b : ℝ) :
    mean (fun p => (P.maximal c (p.1-p.2*v+a) (p.2+b))^10) = P.moment c := by
  have h (y : ℝ) : (∫ x in Period, (P.maximal c (x-y*v+a) (y+b))^10) =
      ∫ x in Period, (P.maximal c x (y+b))^10 := by
    simp only [sub_eq_add_neg,add_assoc]
    exact shift_period (f := fun x => (P.maximal c x (y+b))^10)
      (fun x => by simp only [(P.periodic c x (y+b)).1]) _
  simp only [moment,mean,h]
  exact shift_period (f := fun y => ∫ x in Period, (P.maximal c x y)^10)
    (fun y => by simp only [(fun x => (P.periodic c x y).2)]) _

theorem weighted_ten {ι : Type*} (s : Finset ι) (w z : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) :
    (∑ i ∈ s, w i * z i)^10 ≤ (∑ i ∈ s, w i)^9 * ∑ i ∈ s, w i * z i^10 := by
  let W := ∑ i ∈ s, w i
  rcases (sum_nonneg hw).eq_or_lt with h | h
  · have zero := (sum_eq_zero_iff_of_nonneg hw).mp h.symm
    rw [sum_eq_zero (fun i hi => by rw [zero i hi,zero_mul]),← h]
    norm_num
  have wp : 0 < W := h
  have hh := Real.pow_arith_mean_le_arith_mean_pow_of_even s (fun i => w i / W) z
    (fun i hi => div_nonneg (hw i hi) wp.le) (by rw [← sum_div]; exact div_self wp.ne')
    (by decide : Even 10)
  simp only [div_mul_eq_mul_div,← sum_div,div_pow] at hh
  change _ ≤ W^9 * _
  field_simp at hh
  linarith only [hh]

end GaussCircle.Arc.Horizontal
