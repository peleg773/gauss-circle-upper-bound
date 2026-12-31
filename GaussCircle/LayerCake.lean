module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.Layercake

/-! The last integration in §6. The positive measure μ can absorb
the absolute value of the smoothed density. The three thresholds absorb
the constants and the small power loss in the superlevel bound. -/
@[expose] public noncomputable section
open MeasureTheory Set
namespace GaussCircle.Sieve

def tail (a q t : ℝ) := a ^ q * t ^ (-q)
def capped (a q t : ℝ) : ℝ := if t ≤ a then 1 else tail a q t

theorem capped_nonneg {a t : ℝ} (ha : 0 < a) (ht : 0 < t) (q : ℝ) :
    0 ≤ capped a q t := by
  unfold capped tail
  split <;> positivity

/-- Split at a, the point where the power tail equals one. -/
theorem capped_integral {a q : ℝ} (ha : 0 < a) (hq : 2 ≤ q) :
    IntegrableOn (capped a q) (Ioi 0) ∧ (∫ t in Ioi 0, capped a q t) ≤ 2*a := by
  have hq' : -q < -1 := by linarith
  have e₁ : EqOn (capped a q) (fun _ => 1) (Ioc 0 a) := by
    intro t ht
    exact ite_eq_left ht.2
  have e₂ : EqOn (capped a q) (fun t => a^q * t^(-q)) (Ioi a) := by
    intro t ht
    exact ite_eq_right (not_le.mpr ht)
  have i₁ : IntegrableOn (capped a q) (Ioc 0 a) :=
    (integrableOn_const (by simp : volume (Ioc 0 a) ≠ ⊤)).congr_fun e₁.symm measurableSet_Ioc
  have i₂ : IntegrableOn (capped a q) (Ioi a) :=
    IntegrableOn.congr_fun ((integrableOn_Ioi_rpow_of_lt hq' ha).const_mul (a^q)) e₂.symm measurableSet_Ioi
  rw [← Ioc_union_Ioi_eq_Ioi ha.le, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi i₁ i₂]
  refine ⟨i₁.union i₂, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioc e₁, setIntegral_congr_fun measurableSet_Ioi e₂,
    setIntegral_const, Real.volume_real_Ioc_of_le ha.le, sub_zero, smul_eq_mul, mul_one,
    integral_const_mul, integral_Ioi_rpow_of_lt hq' ha, Real.rpow_add_one ha.ne',
    Real.rpow_neg ha.le]
  have he : a^q * (-( (a^q)⁻¹ * a) / (-q + 1)) = a / (q-1) := by
    have hpos := Real.rpow_pos_of_pos ha q
    rw [show -q + 1 = -(q - 1) by ring, neg_div_neg_eq]
    field_simp
  rw [he]
  have hb : a/(q-1) ≤ a := by
    apply (div_le_iff₀ (by linarith : 0 < q-1)).mpr
    nlinarith
  linarith

/-- The superlevel estimate after Cauchy–Schwarz, with powers 30/2, 22/2,
42/2, suffices for the layer integral. No bound on the total support is needed. -/
theorem three_tails {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (hf : Integrable f μ) (hn : 0 ≤ᵐ[μ] f) {L a b c : ℝ}
    (hL : 0 < L) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (mass : ∀ t : ℝ, 0 < t → μ.real {x | t < f x} ≤ L)
    (levels : ∀ t : ℝ, 0 < t → μ.real {x | t < f x} ≤
      L * (tail a 15 t + tail b 11 t + tail c 21 t)) :
    ∫ x, f x ∂μ ≤ 2*L*(a+b+c) := by
  obtain ⟨ia, ba⟩ := capped_integral ha (by norm_num : (2:ℝ) ≤ 15)
  obtain ⟨ib, bb⟩ := capped_integral hb (by norm_num : (2:ℝ) ≤ 11)
  obtain ⟨ic, bc⟩ := capped_integral hc (by norm_num : (2:ℝ) ≤ 21)
  rw [hf.integral_eq_integral_meas_lt hn]
  calc
    _ ≤ ∫ t in Ioi 0, L * (capped a 15 t + capped b 11 t + capped c 21 t) := by
      apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => by positivity)
        (((ia.add ib).add ic).const_mul L)
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
      change 0 < t at ht
      simp only [Pi.add_apply]
      have a₀ := capped_nonneg ha ht 15
      have b₀ := capped_nonneg hb ht 11
      have c₀ := capped_nonneg hc ht 21
      by_cases h₁ : t ≤ a
      · apply (mass t ht).trans
        rw [show capped a 15 t = 1 from ite_eq_left h₁]
        nlinarith
      by_cases h₂ : t ≤ b
      · apply (mass t ht).trans
        rw [show capped b 11 t = 1 from ite_eq_left h₂]
        nlinarith
      by_cases h₃ : t ≤ c
      · apply (mass t ht).trans
        rw [show capped c 21 t = 1 from ite_eq_left h₃]
        nlinarith
      simpa only [capped, h₁, h₂, h₃, ↓reduceIte] using levels t ht
    _ ≤ _ := by
      have iab : IntegrableOn (fun t => capped a 15 t + capped b 11 t) (Ioi 0) := ia.add ib
      rw [integral_const_mul, integral_add iab ic, integral_add ia ib]
      rw [show 2*L*(a+b+c) = L*(2*a+2*b+2*c) by ring]
      exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add ba bb) bc) hL.le

end GaussCircle.Sieve
