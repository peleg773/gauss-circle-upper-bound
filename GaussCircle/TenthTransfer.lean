module

public import GaussCircle.ArcPatchIntegral
public import GaussCircle.ArcLogCost
public import GaussCircle.SampleTransfer

/-! Lemma 7 at the physical sampling lengths. This implication separates
the third transformation and its errors, the periodic directional estimate,
and the uncut local tenth moment on positive patches. -/
set_option maxHeartbeats 1400000
@[expose] public noncomputable section
namespace GaussCircle.Sampling
open Arc.Horizontal Real

/-- The remaining passage to (4), including uniform error control for
all sixteen masks and the smooth symbol expansion. The statement uses
one controlling patch after taking the weighted average over patches
and modes. The allowed error in the normalized norm is B T^η t. -/
def ThirdTransform : Prop :=
  ∀ C c : ℝ, 2 ≤ C → 2 ≤ c → ∀ η : ℝ, 0 < η → ∃ B : ℝ, 2 ≤ B ∧
    ∀ T W Y t K L : ℝ, 4 ≤ T → 2 ≤ W → W ≤ T → 0 < Y → Y ≤ W^10 →
      1 ≤ t → t ≤ c*W → comparable c K (Y*t/W) → comparable c L (W*t) →
        Order.ten.valid W Y → ∃ P : Patch, P.Regular T W Y t B ∧
          Arc.norm 10 K L t C ≤ B*T^η*(t + P.size W P.maximal)

/-- Proposition 2 restricted to the uncut positive patches in Lemma 7. -/
def LocalTenth : Prop :=
  ∀ B c : ℝ, 2 ≤ B → 2 ≤ c → ∀ η : ℝ, 0 < η → ∃ A : ℝ, 0 < A ∧
    ∀ T W Y t : ℝ, 4 ≤ T → 2 ≤ W → W ≤ T → 0 < Y → Y ≤ W^10 →
      1 ≤ t → t ≤ c*W → Order.ten.valid W Y →
        ∀ P : Patch, P.Regular T W Y t B →
          P.size W P.plain ≤ A*T^η*t*Order.ten.factor W Y

theorem tenth_factor_one {W Y : ℝ} (hw : 2 ≤ W) (hr : Order.ten.valid W Y) :
    1 ≤ Order.ten.factor W Y := by
  unfold Order.factor
  apply Real.one_le_rpow (by linarith)
  apply div_nonneg _ (by norm_num)
  change 0.434 ≤ log Y/(6*log W) ∧ log Y/(6*log W) ≤ 0.62 at hr
  unfold momentLoss
  split
  · linarith
  · exact le_max_of_le_left (by linarith)

theorem tenth_of_patches (tr : ThirdTransform) (localBound : LocalTenth)
    (direction : ∃ C : ℝ, 0 < C ∧ Directional C) : MomentEstimate .ten := by
  intro C c hc hc' η he
  let e := η/3
  have ep : 0 < e := by unfold e; positivity
  obtain ⟨D,dp,dir⟩ := direction
  obtain ⟨B,hb,est⟩ := tr C c hc hc' e ep
  obtain ⟨A,ap,uncut⟩ := localBound B c hb hc' e ep
  obtain ⟨G,gp,loss⟩ := absorb_cost B e (by linarith) ep
  have bp : 0 < B := by linarith
  refine ⟨B*(1+2*D*G*A),by positivity,?_⟩
  intro T W Y t K L ht hw wt yp yu tl tu ck cl valid
  obtain ⟨P,reg,err⟩ := est T W Y t K L ht hw wt yp yu tl tu ck cl valid
  have wp : 0 < W := by linarith
  have tp : 0 < T := by linarith
  have tp' : 0 < t := by linarith
  have h := uncut T W Y t ht hw wt yp yu tl tu valid P reg
  have cut := P.remove_cuts dp dir wp reg
  have le : cutLoss D P.height P.S.card ≤ 2*D*(G*T^e) :=
    mul_le_mul_of_nonneg_left (loss T ht _ _ reg.hmax reg.count) (by positivity)
  have bound := cut.trans (mul_le_mul le h (P.plain_nonneg W wp) (by positivity))
  have one := tenth_factor_one hw valid
  have u := Real.one_le_rpow (by linarith : 1 ≤ T) ep.le
  have sm : t ≤ T^e*T^e*t*Order.ten.factor W Y := by
    refine le_trans ?_ (le_mul_of_one_le_right (by positivity) one)
    exact le_mul_of_one_le_left tp'.le (one_le_mul_of_one_le_of_one_le u u)
  change Arc.norm 10 K L t C ≤ _
  apply err.trans
  refine (mul_le_mul_of_nonneg_left (add_le_add sm bound) (by positivity :
    0 ≤ B*T^e)).trans_eq ?_
  rw [show T^η = (T^e)^3 by
    rw [← Real.rpow_mul_natCast tp.le]; congr 1; unfold e; push_cast; ring]
  ring

end GaussCircle.Sampling
