module

public import GaussCircle.SeparationMoment
public import GaussCircle.Convolution

/-! Scale estimates for the three terms of (36), before the sum in (37).
K ≥ 1 bounds the implicit constants, the dyadic counts, and the losses
in the input estimates. The threshold below allows one factor K from
(37) and a second one from selecting a dominant piece. -/
@[expose] public noncomputable section
open MeasureTheory Set
namespace GaussCircle.Sieve.Separation

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
  {J D Δ K r s t : ℝ}

structure Parameters (J D Δ K : ℝ) : Prop where
  Jpos : 0 < J
  Dpos : 0 < D
  Δpos : 0 < Δ
  loss : 1 ≤ K
  lower : J^(-(12/5 : ℝ)) * Δ^(4/15 : ℝ) ≤ K*D

def widthA (Δ : ℝ) := Δ^(-(1/6 : ℝ))

theorem widthA_pow (hΔ : 0 < Δ) : widthA Δ ^ 6 = 1/Δ := by
  unfold widthA
  rw [← Real.rpow_mul_natCast hΔ.le]
  norm_num [Real.rpow_neg_one]

/-- The numerical consequence of the lower bound on D used after (41). -/
theorem short_scale (h : Parameters J D Δ K) (hr : 0 < r)
    (hc : J*r ≤ K * D^(-(1/4 : ℝ))) :
    J^12 * r^(13/2 : ℝ) ≤ K^8 * (widthA Δ * J^7 / D) := by
  obtain ⟨hJ, hD, hΔ, hK, hl⟩ := h
  have hp : 0 < K := by linarith
  have h₁ : J^(-(3/2 : ℝ)) ≤ K * D^(5/8 : ℝ) * widthA Δ := by
    have hm := Real.rpow_le_rpow (by positivity) hl (by norm_num : (0:ℝ) ≤ 5/8)
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hJ.le,
      ← Real.rpow_mul hΔ.le, Real.mul_rpow hp.le hD.le,
      show -(12/5:ℝ)*(5/8) = -(3/2) by norm_num,
      show (4/15:ℝ)*(5/8) = 1/6 by norm_num] at hm
    unfold widthA
    rw [Real.rpow_neg hΔ.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    exact hm.trans (mul_le_mul_of_nonneg_right
      (Real.rpow_le_self_of_one_le hK (by norm_num)) (by positivity))
  have h₂ : (J*r)^(13/2 : ℝ) ≤ K^7 * D^(-(13/8 : ℝ)) := by
    refine (Real.rpow_le_rpow (by positivity) hc (by norm_num : (0:ℝ) ≤ 13/2)).trans ?_
    rw [Real.mul_rpow hp.le (by positivity), ← Real.rpow_mul hD.le,
      show -(1/4:ℝ)*(13/2) = -(13/8) by norm_num, ← Real.rpow_natCast K 7]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hK (by norm_num))
      (by positivity)
  calc
    _ = J^7 * (J^(-(3/2 : ℝ)) * (J*r)^(13/2 : ℝ)) := by
      rw [Real.mul_rpow hJ.le hr.le, ← mul_assoc (J^(-(3/2 : ℝ))),
        ← Real.rpow_add hJ, show -(3/2:ℝ) + 13/2 = 5 by norm_num, Real.rpow_ofNat]
      ring
    _ ≤ J^7 * (K * D^(5/8 : ℝ) * widthA Δ * (K^7 * D^(-(13/8 : ℝ)))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul h₁ h₂ (by positivity)
        (by unfold widthA; positivity)) (by positivity)
    _ = _ := by
      have he : D^(5/8 : ℝ) * D^(-(13/8 : ℝ)) = 1/D := by
        rw [← Real.rpow_add hD]
        norm_num [Real.rpow_neg_one]
      rw [show K^8 * (widthA Δ * J^7 / D) = K^8 * widthA Δ * J^7 * (1/D) by ring, ← he]
      ring

/-- Short separations from (41). The factor s pays for the number
of ν at this scale. -/
theorem short_contribution (h : Parameters J D Δ K) (hr : 0 < r) (hs : 0 < s)
    (hs' : s ≤ 1) (hc : J*r ≤ K * D^(-(1/4 : ℝ))) :
    K * (s/r)^(11/2 : ℝ) * (J*r)^12 ≤ K^9 * s * (widthA Δ * J^7 / D) := by
  have hscale := short_scale h hr hc
  obtain ⟨hJ, hD, hΔ, hK, _⟩ := h
  have hp : 0 < K := by linarith
  calc
    _ = K * s^(11/2 : ℝ) * (J^12 * r^(13/2 : ℝ)) := by
      rw [Real.div_rpow hs.le hr.le, mul_pow, show r^12 = r^(11/2 : ℝ) * r^(13/2 : ℝ) by
        rw [← Real.rpow_add hr, show (11/2:ℝ) + 13/2 = 12 by norm_num, Real.rpow_ofNat]]
      field_simp
    _ ≤ K * s * (K^8 * (widthA Δ * J^7 / D)) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left
        (Real.rpow_le_self_of_le_one hs.le hs' (by norm_num)) hp.le) hscale
        (by positivity) (by positivity)
    _ = _ := by ring

def threshold (K s t : ℝ) := t^2*s^2/K^2

def upperMoment (μ : Measure α) (f : α → ℝ) (T : ℝ) :=
  ∫ x in {x | T < f x}, f x ^ 11 ∂μ

/-- The long separation estimate uses exactly the two tails of (39) and
the pointwise bound (38). Since r ≤ s, the power 15/2 of N can even be
rounded up to 9. This leaves precisely r⁶ after cancellation. -/
theorem long_contribution (h : Parameters J D Δ K) (hr : 0 < r)
    (hrs : r ≤ s) (hs : s ≤ 1) (ha : r ≤ K * widthA Δ) (ht : 0 < t)
    {f : α → ℝ} (hf : Measurable f) (hn : 0 ≤ f)
    (hm : ∀ x, f x ≤ K*J^2*r*s)
    (hl : TwoTails μ f (K*(J*r)^15*(s/r)^(15/2 : ℝ)) (K*(J*r)^5*(s/r)^5/D)) :
    upperMoment μ f (threshold K s t) ≤
      22 * K^15 * s * (J^15/(Δ*t^8) + widthA Δ*J^7/D) := by
  obtain ⟨hJ, hD, hΔ, hK, _⟩ := h
  have hp : 0 < K := by linarith
  have hs₀ := hr.trans_le hrs
  have hT : 0 < threshold K s t := by unfold threshold; positivity
  have hN : (s/r)^(15/2 : ℝ) ≤ (s/r)^9 := by
    have hN' : 1 ≤ s/r := (one_le_div hr).mpr hrs
    simpa only [Real.rpow_ofNat] using
      Real.rpow_le_rpow_of_exponent_le hN' (by norm_num : (15/2:ℝ) ≤ 9)
  have h₁ : K*(J*r)^15*(s/r)^(15/2 : ℝ) / (threshold K s t)^4 ≤
      K^15 * s * (J^15/(Δ*t^8)) := by
    calc
      _ ≤ K*(J*r)^15*(s/r)^9 / (threshold K s t)^4 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hN (by positivity)) (by positivity)
      _ = K^9 * s * J^15 / t^8 * r^6 := by unfold threshold; field_simp
      _ ≤ K^9 * s * J^15 / t^8 * (K * widthA Δ)^6 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le ha _) (by positivity)
      _ = _ := by rw [mul_pow, widthA_pow hΔ]; field_simp
  have h₂ : K*(J*r)^5*(s/r)^5/D * (K*J^2*r*s) ≤
      K^15 * s * (widthA Δ*J^7/D) := by
    calc
      _ = K^2 * s * (J^7 / D) * (r*s^5) := by field_simp
      _ ≤ K^2 * s * (J^7 / D) * (K * widthA Δ) :=
        mul_le_mul_of_nonneg_left ((mul_le_of_le_one_right hr.le
          (pow_le_one₀ hs₀.le hs)).trans ha) (by positivity)
      _ = K^3 * s * (widthA Δ*J^7/D) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hK (by decide : 3 ≤ 15)) hs₀.le)
        (by unfold widthA; positivity)
  refine (truncated_eleven hf hn (by positivity) (by positivity) hT (by positivity) hm hl).trans ?_
  rw [show 22 * K^15 * s * (J^15/(Δ*t^8) + widthA Δ*J^7/D) =
    22 * (K^15 * s * (J^15/(Δ*t^8)) + K^15 * s * (widthA Δ*J^7/D)) by ring]
  exact mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (by norm_num)

omit [IsFiniteMeasure μ] in
/-- No diagonal remains unless s is at most K³ J/t². Raising this
condition to the tenth power gives the order-42 tail of (36). -/
theorem diagonal_contribution (hJ : 0 < J) (hK : 1 ≤ K) (hs : 0 < s) (ht : 0 < t)
    (hm : μ.real univ ≤ K) :
    upperMoment μ (fun _ => K*J*s) (threshold K s t) ≤ K^42 * s * (J^21 / t^20) := by
  have hp : 0 < K := by linarith
  unfold upperMoment
  by_cases hc : threshold K s t < K*J*s
  · simp only [hc, ofPred_true, setIntegral_const, smul_eq_mul]
    have hcut : s ≤ K^3 * J / t^2 := by
      unfold threshold at hc
      field_simp at hc ⊢
      linarith
    calc
      _ ≤ K * (K*J*s)^11 := mul_le_mul_of_nonneg_right hm (by positivity)
      _ = K^12 * J^11 * s * s^10 := by ring
      _ ≤ K^12 * J^11 * s * (K^3 * J / t^2)^10 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.le hcut _) (by positivity)
      _ = _ := by field_simp
  · simp only [hc, ofPred_false, setIntegral_empty]
    positivity

end GaussCircle.Sieve.Separation
