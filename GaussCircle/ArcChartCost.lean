module

public import GaussCircle.ArcChartIntegral
public import GaussCircle.ArcChartMean
public import GaussCircle.ArcChartLift

/-! Integral of the physical majorant on a single chart. The
Jacobian δ²/L accounts for both radial variables and the slope. -/
set_option maxHeartbeats 1500000
@[expose] public noncomputable section
namespace GaussCircle.Arc.Horizontal.Patch
open Real MeasureTheory Set

variable (P : Patch)

def price (D : ℝ) := (P.chart '' P.region D).indicator P.lifted

theorem price_nonneg (D : ℝ) (x : Point) : 0 ≤ P.price D x :=
  Set.indicator_nonneg (fun x _ => P.lifted_nonneg x) _

theorem price_integrable (D : ℝ) : Integrable (P.price D) :=
  (integrable_indicator_iff (P.chart_compact D).measurableSet).mpr
    (P.lifted_integrable (P.chart_compact D))

theorem maximal_nonneg {W : ℝ} (wp : 0 < W) : 0 ≤ P.size W P.maximal := by
  unfold size maximal mean
  exact div_nonneg (rpow_nonneg (div_nonneg (integral_nonneg fun _ =>
    integral_nonneg fun _ => integral_nonneg fun _ => by positivity) measureReal_nonneg) _) wp.le

theorem maximal_pow {W : ℝ} (wp : 0 < W) (vp : 0 < volume.real P.Q) :
    (∫ y in P.Q, P.maximal y) = volume.real P.Q * (P.size W P.maximal * W)^10 := by
  have hn : 0 ≤ ∫ y in P.Q, P.maximal y := by
    unfold maximal mean
    exact integral_nonneg fun _ => integral_nonneg fun _ => integral_nonneg fun _ => by positivity
  rw [size,div_mul_cancel₀ _ wp.ne',show (1/10:ℝ) = ((↑(10:ℕ):ℝ)⁻¹) by norm_num,
    rpow_inv_natCast_pow (div_nonneg hn vp.le) (by decide : 10 ≠ 0),mul_div_cancel₀ _ vp.ne']

theorem cost {W D : ℝ} (wp : 0 < W) (hd : 1 ≤ D) (lp : 0 < P.L) (dp : 0 < P.δ)
    (vp : 0 < volume.real P.Q) (up : ∀ y ∈ P.Q, 0 < y.1) :
    (∫ x, P.price D x) ≤ P.δ^2/P.L * ((2*D+2) * (volume.real P.Q * (P.size W P.maximal*W)^10)) := by
  have he : (∫ z in P.region D, P.lifted (P.chart z)) =
      ∫ z in P.region D, P.cutValue z ^ 10 := by
    apply setIntegral_congr_fun (measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc))
    intro z hz
    have h : 0 < z.1.1*P.δ/P.L := div_pos (mul_pos (up _ hz.1) dp) lp
    have e : P.inversePoint (P.chart z) = z := by
      change P.inversePoint (Third.physical (P.phaseOffset z.1) z.2.2 (z.1.1*P.δ/P.L) z.2.1) = z
      rw [P.inverse_physical _ _ _ _ h,phaseOffset,add_sub_cancel_left,
        div_mul_cancel₀ _ lp.ne',mul_div_cancel_right₀ _ dp.ne',mul_div_cancel_left₀ _ dp.ne']
    change P.cutValue (P.inversePoint (P.chart z))^10 = P.cutValue z ^ 10
    rw [e]
  rw [price,integral_indicator (P.chart_compact D).measurableSet,P.chart_integral D lp dp up,
    he,← P.maximal_pow wp vp]
  exact mul_le_mul_of_nonneg_left (P.wide_integral D hd) (by positivity)

end GaussCircle.Arc.Horizontal.Patch
