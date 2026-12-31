module

public import GaussCircle.Transformed
public import GaussCircle.ArcStaticMajorant

/-! A version of Lemma 7 with only the constant symbol on the
physical side of the comparison. The site set still varies with u,v.
GaussCircle.Charts constructs the patches and proves this comparison. -/
set_option maxHeartbeats 1500000
@[expose] public noncomputable section
namespace GaussCircle

namespace Sampling
open Arc.Horizontal Arc.Third Real MeasureTheory

def StaticPatches : Prop :=
  ∀ C c : ℝ, 2 ≤ C → 2 ≤ c → ∀ η : ℝ, 0 < η → ∃ B : ℝ, 2 ≤ B ∧
    ∀ T W Y t K L : ℝ, 4 ≤ T → 2 ≤ W → W ≤ T → 0 < Y → Y ≤ W^10 →
      1 ≤ t → t ≤ c*W → comparable c K (Y*t/W) → comparable c L (W*t) →
        Order.ten.valid W Y → ∃ P : Patch, P.Regular T W Y t B ∧
          (256*C^3 ≤ K → StaticMajorant K L t C W (B*T^η*(t + P.size W P.maximal)))

theorem transformed_of_static (src : StaticPatches) : TransformedPatches := by
  intro C c hC hc η he
  obtain ⟨B,hb,patch⟩ := src C c hC hc η he
  have bp : 0 < B := by linarith
  have cp : 0 < c := by linarith
  have Cp : 0 < C := by linarith
  let H := symbolCost C (c^2)*c
  have hp : 0 < H := by unfold H symbolCost; positivity
  have ep : 0 < endpointCost C (c^2) := by unfold endpointCost; positivity
  let A := B + endpointCost C (c^2) + H*B
  have ba : B ≤ 4*A := by unfold A; linarith only [bp,ep,mul_pos hp bp]
  have ha : H*B ≤ A := by unfold A; linarith only [bp,ep]
  have ea : endpointCost C (c^2) ≤ A := by unfold A; linarith only [bp,mul_pos hp bp]
  have ap := ep.trans_le ea
  refine ⟨4*A,hb.trans ba,?_⟩
  intro T W Y t K L hT hw wt hy yu ht tu hk hl valid
  obtain ⟨P,hP,h⟩ := patch T W Y t K L hT hw wt hy yu ht tu hk hl valid
  obtain ⟨kp,lp⟩ := scales_positive hw hy ht hc hk hl
  have lk := (third_lengths hw hy ht tu hc hk hl valid).2.1
  have wp : 0 < W := by linarith
  have tp := zero_lt_one.trans_le ht
  have Tp : 0 < T := by linarith
  have pn : 0 ≤ P.size W P.maximal := by
    unfold Patch.size Patch.maximal mean
    exact div_nonneg (rpow_nonneg (div_nonneg
      (integral_nonneg fun _ => integral_nonneg fun _ => integral_nonneg fun _ => by positivity)
        measureReal_nonneg) _) wp.le
  refine ⟨P,hP.enlarge wp hy tp bp ba,fun large => ?_⟩
  obtain ⟨G,_,gi,ge,gm⟩ := h large
  let Z := t+P.size W P.maximal
  have tz : t ≤ Z := le_add_of_nonneg_right pn
  have zp := tp.trans_le tz
  have e : endpointCost C (c^2)*t ≤ A*T^η*Z := by
    exact mul_le_mul (ea.trans (le_mul_of_one_le_right ap.le
      (one_le_rpow (by linarith : 1 ≤ T) he.le))) tz tp.le (by positivity)
  have hb' : H*(B*T^η*Z) ≤ A*T^η*Z := by rw [← mul_assoc,← mul_assoc]; gcongr
  rw [show 4*A*T^η*(t+P.size W P.maximal) = 4*(A*T^η*Z) by unfold Z; ring]
  apply add_majorant (by positivity) (by positivity) hp.le hb' G gi ge
  intro x hx u ω up eq ho J
  have g := scales_of_physical kp lp hC ht (sq_pos_of_pos cp) lk large up ho hx eq
  apply (g.reduce (x 0) (x 1) J).trans
  apply add_le_add e
  have nn : 0 ≤ plainPeak K L C (x 0) (x 1) u ω := Family.nonneg ..
  have hL : t/L ≤ c/W := by
    rw [div_le_div_iff₀ lp wp,mul_comm t,mul_comm c]
    exact (div_le_iff₀ cp).mp hl.1
  calc
    _ ≤ symbolCost C (c^2)*(c/W)*plainPeak K L C (x 0) (x 1) u ω := by
      have : 0 ≤ symbolCost C (c^2) := by unfold symbolCost; positivity
      gcongr
    _ = H*(plainPeak K L C (x 0) (x 1) u ω / W) := by unfold H; ring
    _ ≤ H*G x := mul_le_mul_of_nonneg_left (gm x hx u ω up eq ho) hp.le

end Sampling

theorem radius_of_static
    (wa : Dual.Wang.EnvelopeInput)
    (levels : Dual.Longer.ProjectedLevels)
    (gm : Cubic.Fixed.Estimate)
    (std : Standard.Estimate)
    (arcs : Sampling.PointArcs)
    (d12 : Sampling.UnweightedMoment .twelve)
    (d8 : Sampling.UnweightedMoment .eight)
    (third : Sampling.StaticPatches)
    (direction : ∃ C : ℝ, 0 < C ∧ Arc.Horizontal.Plane.Estimate C)
    (patches : Sampling.EnvelopeInputs) : RadiusBound :=
  radius_of_transformed wa levels gm std arcs d12 d8 (Sampling.transformed_of_static third)
    direction patches

end GaussCircle
