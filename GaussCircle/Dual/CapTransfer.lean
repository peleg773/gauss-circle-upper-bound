module

public import GaussCircle.Dual.Transfer
public import GaussCircle.WhitneyFamily

/-! In §7.2 the block length is large enough for the entire partition
of §6. The two analytic estimates for separated products now refer to
the explicitly constructed dyadic cells. -/
set_option maxHeartbeats 1100000
@[expose] public noncomputable section
namespace GaussCircle.Dual
open Sieve.Separation Sieve.Separation.Whitney

theorem cap_room {T p m K : ℝ} (ht : 1 ≤ T) (hr : middleRange p m)
    (hm : m ≤ 1/2) (hk : 10000 ≤ K) :
    2 ≤ K*widthA (delta T p m)*(sixthLength T p m:ℝ) := by
  obtain ⟨lo,hi,_⟩ := hr
  have tp := zero_lt_one.trans_le ht
  have kp : 0 < K := by linarith
  have dp : 0 < delta T p m := by unfold delta D'; positivity
  have ap : 0 < widthA (delta T p m) := by unfold widthA; positivity
  have base := (sixth_bounds ht (by linarith : 0.6255 ≤ p) hm).2.1
  have upper : delta T p m ≤ deltaConstant*(sixthLength T p m:ℝ)^6 := by
    apply (delta_bound ht (by linarith) hi hm).trans
    apply mul_le_mul_of_nonneg_left _ (by unfold deltaConstant; positivity)
    apply le_trans _ (pow_le_pow_left₀ (by positivity) base 6)
    rw [← Real.rpow_mul_natCast tp.le]
    apply Real.rpow_le_rpow_of_exponent_le ht
    push_cast
    unfold d₆ ξ
    linarith
  apply le_of_pow_le_pow_left₀ (by decide : (6:ℕ) ≠ 0) (by positivity)
  rw [mul_pow,mul_pow,widthA_pow dp,mul_one_div,div_mul_eq_mul_div,le_div_iff₀ dp]
  apply (mul_le_mul_of_nonneg_left upper (by norm_num : (0:ℝ) ≤ 2^6)).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((by norm_num [deltaConstant] :
    (2:ℝ)^6*deltaConstant ≤ 10000^6).trans (pow_le_pow_left₀ (by norm_num) hk _)) (by positivity)

/-- The remaining level-set inputs (37), (39), (41). The lower bounds on
the loss constant cover all grid sizes, including the initial bounded range. -/
def LocalizedCaps : Prop :=
  ∀ η : ℝ, 0 < η → ∃ K : ℝ, 10000+2/η ≤ K ∧ minConstant ≤ K ∧
    ∀ T : ℝ, 4 ≤ T → ∀ b : Block T, middleRange b.p b.m →
      4*D T b.p b.m ≤ 1 → let J := sixthLength T b.p b.m
      AnalyticCaps J (D T b.p b.m) (delta T b.p b.m) (K*(J:ℝ)^η)

theorem levels_of_caps (src : LocalizedCaps) : LocalizedLevels := by
  intro η ep
  obtain ⟨K,hk,km,est⟩ := src η ep
  have k : 10000 ≤ K := by linarith only [hk,show 0 < 2/η by positivity]
  refine ⟨K,by linarith,km,?_⟩
  intro T ht b hr hw J
  have tp : 0 < T := by linarith
  have hb : 1 ≤ T := by linarith
  have hm := (b.parameters ht).1
  have jp : 0 < J := (sixth_bounds hb (by linarith only [hr.1] : 0.6255 ≤ b.p) hm).1
  have j1 : 1 ≤ (J:ℝ) := by exact_mod_cast jp
  have ks : 10000 ≤ K*(J:ℝ)^η := k.trans
    (le_mul_of_one_le_right (by linarith) (Real.one_le_rpow j1 ep.le))
  have dp : 0 < delta T b.p b.m := by unfold delta D'; positivity
  exact Whitney.outer (room jp dp ep (by linarith only [hk])) (cap_room hb hr hm ks)
    (by unfold D; positivity) (est T ht b hr hw)

end GaussCircle.Dual
