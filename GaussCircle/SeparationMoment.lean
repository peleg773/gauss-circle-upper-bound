module

public import GaussCircle.LayerCake

/-! Section 6. Integration of the two power tails. Work on a general
measure space so that the localized products on all of Euclidean space
can also be treated. In particular only positive superlevels need be finite. -/
@[expose] public noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace GaussCircle.Sieve

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}

/-- A layer-cake bound for the (n+1)-st moment. The majorant controls
the distribution function times the Jacobian without its constant factor. -/
theorem moment_of_tail_majorant (n : ℕ) (hf : Measurable f) (hn : 0 ≤ f)
    (hfin : ∀ t : ℝ, 0 < t → μ {x | t < f x} ≠ ∞)
    {g : ℝ → ℝ} (hg : IntegrableOn g (Ioi 0))
    (h : ∀ t : ℝ, 0 < t → μ.real {x | t < f x} * t^n ≤ g t) :
    Integrable (fun x => f x ^ (n+1)) μ ∧
      (∫ x, f x ^ (n+1) ∂μ) ≤ (n+1 : ℝ) * ∫ t in Ioi 0, g t := by
  let w := fun t : ℝ => (n+1 : ℝ) * t^n
  have hw : Continuous w := by unfold w; fun_prop
  have hw' : ∀ᵐ t ∂volume.restrict (Ioi 0), 0 ≤ w t := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    change 0 < t at ht
    unfold w
    positivity
  have hpow (y : ℝ) : (∫ t in (0:ℝ)..y, w t) = y ^ (n+1) := by
    unfold w
    rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero _),
      sub_zero]
    field_simp
  have he := lintegral_comp_eq_lintegral_meas_lt_mul μ
    (Filter.Eventually.of_forall hn) hf.aemeasurable (fun _ _ => hw.intervalIntegrable _ _) hw'
  simp_rw [hpow] at he
  have hnn : 0 ≤ᵐ[μ] fun x => f x ^ (n+1) :=
    Filter.Eventually.of_forall fun x => pow_nonneg (hn x) _
  have hgn : 0 ≤ᵐ[volume.restrict (Ioi 0)] fun t => (n+1 : ℝ) * g t := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    change 0 < t at ht
    exact mul_nonneg (by positivity) (le_trans (by positivity) (h t ht))
  have hbound : (∫⁻ x, ENNReal.ofReal (f x ^ (n+1)) ∂μ) ≤
      ENNReal.ofReal (∫ t in Ioi 0, (n+1 : ℝ) * g t) := by
    rw [he, ofReal_integral_eq_lintegral_ofReal (hg.const_mul _) hgn]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    change 0 < t at ht
    rw [← ENNReal.ofReal_toReal (hfin t ht), ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
    apply ENNReal.ofReal_le_ofReal
    change μ.real {x | t < f x} * ((n+1 : ℝ) * t^n) ≤ _
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (h t ht) (by positivity)
  have hi : Integrable (fun x => f x ^ (n+1)) μ :=
    ⟨(hf.pow_const _).aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hnn).mpr
      (hbound.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hi, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi hnn] at hbound
  rw [← integral_const_mul]
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg_of_ae hgn)).mp hbound

/-- The two coefficients of (39) or (40), without the powers of z. -/
def TwoTails (μ : Measure α) (f : α → ℝ) (a b : ℝ) : Prop :=
  ∀ z : ℝ, 0 < z → μ.real {x | z < f x} ≤ a / z^15 + b / z^10

/-- Integrate (39) above T, including the bottom layer. Below T the
distribution function of the restriction is bounded by its value at T.
The order-10 tail is used only up to the absolute bound M from (38). -/
theorem truncated_eleven [IsFiniteMeasure μ] (hf : Measurable f) (hn : 0 ≤ f)
    {a b T M : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hT : 0 < T) (hM : 0 ≤ M)
    (hm : ∀ x, f x ≤ M) (hl : TwoTails μ f a b) :
    (∫ x in {x | T < f x}, f x ^ 11 ∂μ) ≤ 22 * (a / T^4 + b * M) := by
  let ν := μ.restrict {x | T < f x}
  let u (t : ℝ) := a / T^5 * capped T 5 t
  let v := (Ioc 0 M).indicator (fun _ => b)
  obtain ⟨ic, bc⟩ := capped_integral hT (by norm_num : (2:ℝ) ≤ 5)
  have iu : IntegrableOn u (Ioi 0) := ic.const_mul _
  have iv : IntegrableOn v (Ioi 0) := by
    apply Integrable.integrableOn
    exact (integrable_indicator_iff measurableSet_Ioc).mpr (integrableOn_const (by simp))
  have hbound (t : ℝ) (ht : 0 < t) :
      ν.real {x | t < f x} * t^10 ≤ u t + v t := by
    rw [show ν.real {x | t < f x} = μ.real {x | max t T < f x} by
      rw [measureReal_restrict_apply (measurableSet_lt measurable_const hf)]
      simp only [ofPred_and, max_lt_iff]]
    by_cases hm' : t ≤ M
    · have hp : 0 < max t T := lt_of_lt_of_le ht (le_max_left ..)
      have hh := mul_le_mul (hl _ hp) (pow_le_pow_left₀ ht.le (le_max_left t T) 10)
        (by positivity) (by positivity)
      refine hh.trans (le_of_eq ?_)
      rw [show v t = b from indicator_of_mem (show t ∈ Ioc 0 M from ⟨ht, hm'⟩) _]
      unfold u capped tail
      split
      · rename_i hle
        rw [max_eq_right hle]
        field_simp
      · rename_i hle
        rw [max_eq_left (le_of_not_ge hle), Real.rpow_neg ht.le, Real.rpow_ofNat,
          Real.rpow_ofNat]
        field_simp
    · have hempty : {x | max t T < f x} = ∅ :=
        eq_empty_iff_forall_notMem.mpr fun x => not_lt.mpr
          ((hm x).trans ((le_of_not_ge hm').trans (le_max_left ..)))
      rw [hempty, measureReal_empty, zero_mul]
      exact add_nonneg (mul_nonneg (by positivity) (capped_nonneg hT ht _))
        (indicator_nonneg (fun _ _ => hb) _)
  refine (moment_of_tail_majorant 10 hf hn (fun _ _ => measure_ne_top ν _)
    (iu.add iv) hbound).2.trans ?_
  have bv : (∫ t in Ioi 0, v t) = M*b := by
    unfold v
    rw [integral_indicator measurableSet_Ioc,
      Measure.restrict_restrict_of_subset Ioc_subset_Ioi_self, setIntegral_const,
      Real.volume_real_Ioc_of_le hM, sub_zero, smul_eq_mul]
  have bu : (∫ t in Ioi 0, u t) ≤ 2 * (a / T^4) := by
    unfold u
    rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left bc (by positivity : 0 ≤ a / T^5)).trans_eq ?_
    field_simp
  simp only [Pi.add_apply]
  rw [integral_add iu iv, bv]
  push_cast
  linarith [mul_nonneg hb hM]

end GaussCircle.Sieve
