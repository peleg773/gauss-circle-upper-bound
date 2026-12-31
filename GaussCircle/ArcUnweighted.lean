module

public import GaussCircle.ArcMasks

/-! The probability norm with no derivative weights. The maximum over
cuts is still inside the integral, with the positive band unchanged. -/
@[expose] public noncomputable section
namespace GaussCircle.Arc
open MeasureTheory Finset

def unweighted (q K L t c : ℝ) : ℝ := size q K L t c 0 / Real.sqrt (K*L)

theorem unweighted_le_norm (q K L t c : ℝ) :
    unweighted q K L t c ≤ norm q K L t c :=
  div_le_div_of_nonneg_right (le_sup' _ (mem_univ _)) (Real.sqrt_nonneg _)

variable {q K L c : ℝ}

theorem size_le_zero_mask (hq : 0 < q) (hK : 0 < K) (hL : 0 < L) (hc : 1 ≤ c)
    (t : ℝ) (m : Mask) : size q K L t c m ≤ c^7 * size q K L t c 0 := by
  have cp := zero_lt_one.trans_le hc
  have hp : 0 ≤ c^7 := by positivity
  have int := setIntegral_mono_on (integrable_peak_rpow hq.le K L t c m)
    ((integrable_peak_rpow hq.le K L t c 0).const_mul ((c^7)^q)) measurableSet_Icc
    (fun x _ => (Real.rpow_le_rpow (peak_nonneg _ _ _ _ _)
      (peak_le_zero_mask hK hL hc m x) hq.le).trans_eq
        (Real.mul_rpow hp (peak_nonneg _ _ _ _ _)))
  rw [integral_const_mul] at int
  have h0 (j : Mask) : 0 ≤ ∫ x in window K t c, peak K L c j x ^ q :=
    integral_nonneg fun x => Real.rpow_nonneg (peak_nonneg _ _ _ _ x) _
  unfold size
  refine (Real.rpow_le_rpow (div_nonneg (h0 m) measureReal_nonneg)
    (div_le_div_of_nonneg_right int measureReal_nonneg) (by positivity : 0 ≤ 1/q)).trans_eq ?_
  rw [mul_div_assoc, Real.mul_rpow (Real.rpow_nonneg hp _) (div_nonneg (h0 0) measureReal_nonneg),
    ← Real.rpow_mul hp, mul_one_div_cancel hq.ne', Real.rpow_one]

theorem norm_le_unweighted (hq : 0 < q) (hK : 0 < K) (hL : 0 < L) (hc : 1 ≤ c) (t : ℝ) :
    norm q K L t c ≤ c^7 * unweighted q K L t c := by
  obtain ⟨m,hm⟩ := norm_attained q K L t c
  rw [hm, unweighted, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (size_le_zero_mask hq hK hL hc t m) (Real.sqrt_nonneg _)

end GaussCircle.Arc
