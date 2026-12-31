module

public import GaussCircle.Localized
public import GaussCircle.ArcRowMajorant
public import GaussCircle.ArcRowLengths
public import GaussCircle.ArcRowAverage

/-! Lemma 7 after the third van der Corput transformation. It remains
to pass from the dual sums, with their exact saddles, to the regular
patches of (4). This formulation does not require a moment estimate
on any original sum as part of the patch comparison. -/
set_option maxHeartbeats 1500000
@[expose] public noncomputable section
namespace GaussCircle

namespace Sampling
open Arc.Horizontal Arc.Third Real MeasureTheory

/-- One controlling patch and a majorant for the dual sums only.
There is no estimate required of that patch for bounded K. -/
def TransformedPatches : Prop :=
  ∀ C c : ℝ, 2 ≤ C → 2 ≤ c → ∀ η : ℝ, 0 < η → ∃ B : ℝ, 2 ≤ B ∧
    ∀ T W Y t K L : ℝ, 4 ≤ T → 2 ≤ W → W ≤ T → 0 < Y → Y ≤ W^10 →
      1 ≤ t → t ≤ c*W → comparable c K (Y*t/W) → comparable c L (W*t) →
        Order.ten.valid W Y → ∃ P : Patch, P.Regular T W Y t B ∧
          (256*C^3 ≤ K → Majorant K L t C (B*T^η*(t + P.size W P.maximal)))

private theorem patch_nn (P : Patch) {W : ℝ} (wp : 0 < W) :
    0 ≤ P.size W P.maximal := by
  unfold Patch.size Patch.maximal mean
  exact div_nonneg (rpow_nonneg (div_nonneg
    (integral_nonneg fun _ => integral_nonneg fun _ => integral_nonneg fun _ => by positivity)
      measureReal_nonneg) _) wp.le

theorem third_of_transformed (src : TransformedPatches) : UnweightedThird := by
  intro C c hC hc η he
  obtain ⟨B,hb,patch⟩ := src C c hC hc η he
  obtain ⟨D,dp,est⟩ := prefix_transform hC (c^2)
  obtain ⟨E,ep,rem⟩ := third_remainder hc he
  have bp : 0 < B := by linarith
  have cp : 0 < c := by linarith
  have Cp : 0 < C := by linarith
  let A := B+D*E+256*C^5*c
  have ba : B ≤ A := by unfold A; linarith only [mul_pos dp ep,show 0 < 256*C^5*c by positivity]
  have ap := bp.trans_le ba
  have ba' : B ≤ 4*A := by linarith
  refine ⟨4*A,hb.trans ba',?_⟩
  intro T W Y t K L hT hw wt hy yu ht tu hk hl valid
  obtain ⟨P,hP,h⟩ := patch T W Y t K L hT hw wt hy yu ht tu hk hl valid
  obtain ⟨kp,lp⟩ := scales_positive hw hy ht hc hk hl
  obtain ⟨tL,LK,LW⟩ := third_lengths hw hy ht tu hc hk hl valid
  have wp : 0 < W := by linarith
  have tp := zero_lt_one.trans_le ht
  have Tp : 0 < T := by linarith
  have nn := patch_nn P wp
  let Z := t+P.size W P.maximal
  have tz : t ≤ Z := le_add_of_nonneg_right nn
  have zp := tp.trans_le tz
  let R := A*T^η*Z
  have rp : 0 < R := by unfold R; positivity
  have rr : A ≤ R := (le_mul_of_one_le_right ap.le (one_le_rpow
      (show 1 ≤ T by linarith) he.le)).trans
    (le_mul_of_one_le_right (by positivity) (ht.trans tz))
  refine ⟨P,hP.enlarge wp hy tp bp ba',?_⟩
  rw [show 4*A*T^η*(t+P.size W P.maximal) = 4*R by unfold R Z; ring]
  by_cases large : 256*C^3 ≤ K
  · have lt' : L ≤ c^2*T^2 := LW.trans (by gcongr)
    have e : D*remainder K L t ≤ R := by
      apply (mul_le_mul_of_nonneg_left (rem T K L t hT kp lp ht LK lt') dp.le).trans
      have de : D*E ≤ A := by unfold A; linarith only [bp,show 0 < 256*C^5*c by positivity]
      rw [← mul_assoc,← mul_assoc]
      unfold R
      gcongr
    obtain ⟨G,gn,gi,ge,gm⟩ := h large
    have br : B*T^η*(t+P.size W P.maximal) ≤ R :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ba (by positivity)) zp.le
    apply Arc.average_ten kp lp tp hC rp G gn gi (ge.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) br 10) measureReal_nonneg))
    intro x hx
    obtain ⟨u,ω,up,eq,ho,err⟩ := est K L t large lp ht tL x hx
    obtain ⟨J,hj⟩ := Arc.peak_attained K L C 0 x
    rw [hj]
    apply (div_le_div_of_nonneg_right
      (norm_le_norm_sub_add _ (transformed K L C J (x 0) (x 1) u ω)) (sqrt_nonneg _)).trans
    rw [add_div]
    exact add_le_add ((err J).trans e) (gm x hx u ω up eq ho J)
  · apply Arc.average_ten kp lp tp hC rp (fun _ => 0) (fun _ _ => le_rfl)
    · simp
    · simp only [zero_pow (by decide : 10 ≠ 0),integral_zero]
      positivity
    intro x _
    rw [add_zero]
    exact (bounded_peak kp lp cp Cp (le_of_not_ge large) LK x).trans
      (le_trans (by unfold A; linarith only [bp,mul_pos dp ep]) rr)

end Sampling

theorem radius_of_transformed
    (wa : Dual.Wang.EnvelopeInput)
    (levels : Dual.Longer.ProjectedLevels)
    (gm : Cubic.Fixed.Estimate)
    (std : Standard.Estimate)
    (arcs : Sampling.PointArcs)
    (d12 : Sampling.UnweightedMoment .twelve)
    (d8 : Sampling.UnweightedMoment .eight)
    (third : Sampling.TransformedPatches)
    (direction : ∃ C : ℝ, 0 < C ∧ Arc.Horizontal.Plane.Estimate C)
    (patches : Sampling.EnvelopeInputs) : RadiusBound :=
  radius_of_localized wa levels gm std arcs d12 d8 (Sampling.third_of_transformed third)
    direction patches

end GaussCircle
