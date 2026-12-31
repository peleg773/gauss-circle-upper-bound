module

public import GaussCircle.ArcUnweighted

@[expose] public noncomputable section
namespace GaussCircle.Arc
open Real MeasureTheory

/-- A pointwise row bound with an error controlled in the tenth moment. -/
theorem average_ten {K L t C R : ℝ} (kp : 0 < K) (lp : 0 < L) (tp : 0 < t) (hc : 2 ≤ C)
    (rp : 0 < R) (G : Point → ℝ) (nn : ∀ x ∈ window K t C, 0 ≤ G x)
    (gi : IntegrableOn (fun x => G x ^ (10:ℕ)) (window K t C))
    (ge : (∫ x in window K t C, G x ^ (10:ℕ)) ≤ volume.real (window K t C)*R^10)
    (h : ∀ x ∈ window K t C, peak K L C 0 x / √(K*L) ≤ R + G x) :
    unweighted 10 K L t C ≤ 4*R := by
  have sp : 0 < √(K*L) := by positivity
  have vp := window_volume_pos kp tp hc
  have bound (x : Point) (hx : x ∈ window K t C) :
      peak K L C 0 x ^ (10:ℝ) ≤ (2*√(K*L))^10 * (R^10 + G x^10) := by
    have gx := nn x hx
    have hp : peak K L C 0 x ≤ 2*√(K*L) * max R (G x) := by
      calc
        _ ≤ (R + G x) * √(K*L) := (div_le_iff₀ sp).mp (h x hx)
        _ ≤ (max R (G x) + max R (G x)) * √(K*L) :=
          mul_le_mul_of_nonneg_right (add_le_add (le_max_left ..) (le_max_right ..)) sp.le
        _ = _ := by ring
    rw [Real.rpow_ofNat]
    apply (pow_le_pow_left₀ (peak_nonneg ..) hp 10).trans
    rw [mul_pow]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rcases le_total (G x) R with hg | hg
    · rw [max_eq_left hg]
      exact le_add_of_nonneg_right (by positivity)
    · rw [max_eq_right hg]
      exact le_add_of_nonneg_left (by positivity)
  have ri : IntegrableOn (fun _ : Point => R^10) (window K t C) :=
    integrableOn_const (window_finite K t C)
  have si : IntegrableOn (fun x => R^10 + G x^10) (window K t C) := ri.add gi
  have hi := setIntegral_mono_on (integrable_peak_rpow (by norm_num : (0:ℝ) ≤ 10) K L t C 0)
    (si.const_mul ((2*√(K*L))^10)) measurableSet_Icc bound
  rw [integral_const_mul, integral_add ri gi, setIntegral_const, smul_eq_mul] at hi
  have avg : (∫ x in window K t C, peak K L C 0 x ^ (10:ℝ)) / volume.real (window K t C)
      ≤ (4*R*√(K*L))^10 := by
    rw [div_le_iff₀ vp]
    apply hi.trans
    calc
      _ ≤ (2*√(K*L))^10 * (volume.real (window K t C)*R^10 + volume.real (window K t C)*R^10) :=
        mul_le_mul_of_nonneg_left (add_le_add_right ge _) (by positivity)
      _ = 2 * ((2*R*√(K*L))^10 * volume.real (window K t C)) := by ring
      _ ≤ (2:ℝ)^10 * ((2*R*√(K*L))^10 * volume.real (window K t C)) :=
        mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = _ := by ring
  rw [unweighted, div_le_iff₀ sp, size]
  have pos : 0 ≤ ∫ x in window K t C, peak K L C 0 x ^ (10:ℝ) :=
    integral_nonneg fun x => Real.rpow_nonneg (peak_nonneg ..) _
  refine (Real.rpow_le_rpow (div_nonneg pos vp.le) avg (by norm_num : (0:ℝ) ≤ 1/10)).trans_eq ?_
  rw [← Real.rpow_natCast_mul (by positivity), show (↑(10:ℕ):ℝ)*(1/10) = 1 by norm_num,
    Real.rpow_one]

end GaussCircle.Arc
