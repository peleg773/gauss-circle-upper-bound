module

public import GaussCircle.ArcSymbolAmplitude
public import GaussCircle.ArcSymbolRemainder

/-! A variation on the smooth expansion of Lemma 7. Pointwise
Abel summation and the convergent exponential series reduce the
maximal sum to the constant symbol, with its original three cuts. -/
set_option maxHeartbeats 1500000
@[expose] public noncomputable section
namespace GaussCircle.Arc.Third
open Real Finset Horizontal CommonPrime

def plainCoeff (u v : ℝ) (p : Site) := osc (p.2*u/offset v p)

def plainPeak (K L C v α u ω : ℝ) :=
  (cuts (dualSites K L C full u v) v).maximal (plainCoeff u v) (α-ω*v) ω

def symbolCost (C R : ℝ) := 8*C^3*Real.exp (8*C^8*R*(2*π))

theorem plain_on_patch (P : Patch) (y : ℝ × ℝ) (p : Site) (lp : 0 < P.L)
    (dp : 0 < P.δ) (h : offset (P.phaseOffset y) p ≠ 0) (one : P.symbol = fun _ => 1) :
    plainCoeff (y.1*P.δ/P.L) (P.phaseOffset y) p = P.amplitude y p := by
  rw [Patch.amplitude,one,one_mul,P.phase_identity p y lp dp h]
  rfl

variable {K L C t R u ω : ℝ}
namespace Scales
variable (g : Scales K L C t R u ω)
include g

theorem moving_multiplier (v : ℝ) :
    Multiplier (dualSites K L C full u v) v (fun p => moving p.2 u (offset v p) ω)
      (symbolCost C R*(t*√(K/L))) := by
  have h := ((g.amplitude_multiplier v).mul (g.residual_multiplier v).oscillation).mul
    (Multiplier.constant _ _ (osc (-(1/8))) (le_of_eq (osc_norm _)))
  rw [show 8*C^3*(t*√(K/L))*Real.exp (8*C^8*R*(2*π))*1 =
    symbolCost C R*(t*√(K/L)) by unfold symbolCost; ring] at h
  refine h.congr (fun p _ => ?_)
  rw [mul_assoc,← osc_add,← sub_eq_add_neg]
  rfl

theorem peak_static (v α : ℝ) :
    horizontalPeak K L C v α u ω ≤ symbolCost C R*(t*√(K/L))*plainPeak K L C v α u ω :=
  (g.moving_multiplier v).maximal (plainCoeff u v) (α-ω*v) ω

theorem reduce (v α : ℝ) (J : Cuts) :
    ‖transformed K L C J v α u ω‖ / √(K*L) ≤
      endpointCost C R*t + symbolCost C R*(t/L)*plainPeak K L C v α u ω := by
  have kp := g.kp
  have lp := g.lp
  apply (div_le_div_of_nonneg_right
    (norm_le_norm_sub_add _ (referenceSum K L C J v α u ω)) (sqrt_nonneg _)).trans
  rw [add_div]
  apply add_le_add (g.endpoints J v α)
  apply (div_le_div_of_nonneg_right ((g.peak_le v α J).trans (g.peak_static v α))
    (sqrt_nonneg _)).trans_eq
  rw [sqrt_div kp.le,sqrt_mul kp.le]
  have sk := sqrt_pos.mpr kp
  have sl := sqrt_pos.mpr lp
  field_simp
  ring_nf
  simp only [sq_sqrt lp.le]

end Scales
end GaussCircle.Arc.Third
