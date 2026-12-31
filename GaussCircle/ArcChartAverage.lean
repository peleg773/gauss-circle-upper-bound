module

public import GaussCircle.ArcChartVolume
public import GaussCircle.ArcChartCost

/-! The average over a family of regular patches has a uniform
bound in terms of its largest maximal norm. -/
set_option maxHeartbeats 1400000
@[expose] public noncomputable section
namespace GaussCircle.Arc.Horizontal.Patch
open Real MeasureTheory

def chartLoss (C c : ℝ) := 2*C^2*c^4 * (2*(2*C^2)+2)

theorem Frame.average {T W Y t K L C c B a b A : ℝ} {n : ℕ} {P : Patch}
    (f : P.Frame T W Y t L C c B a b) (hc : 2 ≤ C) (hc' : 2 ≤ c)
    (yp : 0 < Y) (ht : 1 ≤ t) (kp : 0 < K) (lp : 0 < L) (bn : 0 ≤ b)
    (nb : (n:ℝ)*b = t^2) (scale : Y*t^2 ≤ c^2*(K*L)) (wp : 0 < W) (bp : 0 < B)
    (bound : (1+chartLoss C c)*P.size W P.maximal ≤ A) :
    (n:ℝ)*(∫ x, P.price (2*C^2) x) ≤ volume.real (window K t C)*(A*W)^10 := by
  have tp := zero_lt_one.trans_le ht
  have pp : 0 < P.L := by rwa [f.length]
  have dp : 0 < P.δ := by rw [f.reg.scale]; positivity
  have vp : 0 < volume.real P.Q := ENNReal.toReal_pos (P.volume_pos bp yp f.reg).ne'
    isCompact_Icc.measure_ne_top
  have up (y : ℝ × ℝ) (hy : y ∈ P.Q) : 0 < y.1 :=
    (div_pos yp bp).trans_le (f.reg.vertical y hy).1.1
  have hD : 1 ≤ 2*C^2 := by nlinarith
  have h := P.cost wp hD pp dp vp up
  have m := f.mass hc hc' yp ht kp lp bn nb scale
  let F := (P.size W P.maximal * W)^10
  let V := volume.real (window K t C)
  have sc : 0 ≤ chartLoss C c := by unfold chartLoss; positivity
  have nn := P.maximal_nonneg wp
  have loss : chartLoss C c ≤ (1+chartLoss C c)^10 :=
    (le_add_of_nonneg_left zero_le_one).trans (le_self_pow₀ (by linarith) (by decide))
  calc
    _ ≤ (n:ℝ) * (P.δ^2/P.L * ((2*(2*C^2)+2) * (volume.real P.Q * F))) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = ((n:ℝ)*(P.δ^2/P.L)*volume.real P.Q)*((2*(2*C^2)+2)*F) := by ring
    _ ≤ (V*(2*C^2*c^4))*((2*(2*C^2)+2)*F) :=
      mul_le_mul_of_nonneg_right m (by unfold F; positivity)
    _ = V*(chartLoss C c*F) := by unfold chartLoss; ring
    _ ≤ V*((1+chartLoss C c)^10*F) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right loss (by unfold F; positivity))
        measureReal_nonneg
    _ ≤ _ := by
      unfold F V
      rw [← mul_pow,← mul_assoc (1+chartLoss C c)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_right bound wp.le) _) measureReal_nonneg

end GaussCircle.Arc.Horizontal.Patch
