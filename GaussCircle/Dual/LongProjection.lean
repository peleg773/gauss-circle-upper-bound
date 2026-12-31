module

public import GaussCircle.Dual.LongLength

/-! Projection hypotheses and level-set transfer at the alternative lengths. -/
set_option maxHeartbeats 1500000
@[expose] public noncomputable section
namespace GaussCircle.Dual.Longer
open Sieve.Separation Sieve.Separation.Whitney

def ProjectedLevels : Prop :=
  ∀ η : ℝ, 0 < η → ∃ C : ℝ, 1 ≤ C ∧
    ∀ T : ℝ, 4 ≤ T → ∀ b : Block T, middleRange b.p b.m →
      4*D T b.p b.m ≤ 1 → let J := longLength T b.p b.m
      Projected J (D T b.p b.m) (longDelta T b.p b.m) (C*(J:ℝ)^η)

theorem cap_room {T p m K : ℝ} (ht : 1 ≤ T) (hr : middleRange p m)
    (hm : m ≤ 1/2) (hk : 10000 ≤ K) :
    2 ≤ K*widthA (longDelta T p m)*(longLength T p m:ℝ) := by
  obtain ⟨lo,hi,_⟩ := hr
  have tp := zero_lt_one.trans_le ht
  have kp : 0 < K := by linarith
  have dp : 0 < longDelta T p m := by unfold longDelta D'; positivity
  have ap : 0 < widthA (longDelta T p m) := by unfold widthA; positivity
  have base := (long_bounds ht (by linarith : 0.6255 ≤ p) hm).2.1
  have upper : longDelta T p m ≤ deltaConstant*(longLength T p m:ℝ)^6 := by
    apply (long_delta_bound ht (by linarith) hi hm).trans
    apply mul_le_mul_of_nonneg_left _ (by unfold deltaConstant; positivity)
    apply le_trans _ (pow_le_pow_left₀ (by positivity) base 6)
    rw [← Real.rpow_mul_natCast tp.le]
    apply Real.rpow_le_rpow_of_exponent_le ht
    push_cast
    unfold d₆L ξL
    linarith
  apply le_of_pow_le_pow_left₀ (by decide : (6:ℕ) ≠ 0) (by positivity)
  rw [mul_pow,mul_pow,widthA_pow dp,mul_one_div,div_mul_eq_mul_div,le_div_iff₀ dp]
  apply (mul_le_mul_of_nonneg_left upper (by norm_num : (0:ℝ) ≤ 2^6)).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((by norm_num [deltaConstant] :
    (2:ℝ)^6*deltaConstant ≤ 10000^6).trans (pow_le_pow_left₀ (by norm_num) hk _)) (by positivity)

private theorem cost_bounds {C W K u : ℝ} (cp : 1 ≤ C) (up : 1 ≤ u)
    (kc : C ≤ K) (kl : longCost C W ≤ K) (ks : 25*C^2 ≤ K) :
    C*u ≤ K*u^3 ∧ longCost (C*u) (W*u) ≤ K*u^3 ∧ 25*(C*u)^2 ≤ K*u^3 := by
  have kp := (zero_le_one.trans cp).trans kc
  refine ⟨mul_le_mul kc (le_self_pow₀ up (by decide)) (zero_le_one.trans up) kp,?_,?_⟩
  · rw [show longCost (C*u) (W*u) = longCost C W*u^3 by unfold longCost Wang.price; ring]
    exact mul_le_mul_of_nonneg_right kl (by positivity)
  · rw [mul_pow,← mul_assoc]
    exact mul_le_mul ks (pow_le_pow_right₀ up (by decide)) (by positivity) kp

theorem level_input {T p m K η : ℝ} (ht : 1 ≤ T) (hr : middleRange p m)
    (hm : m ≤ 1/2) (he : 0 < η) (hk : 1 ≤ K) (hk' : minConstant ≤ K)
    (ho : OuterEstimate (longLength T p m) (D T p m) (longDelta T p m)
      (K*(longLength T p m : ℝ)^(η/57))) :
    Sieve.LevelEstimate (longLength T p m) (D T p m) (longDelta T p m)
      (levelLoss K * (longLength T p m : ℝ)^η) := by
  obtain ⟨lo,hi,ml⟩ := hr
  have hj := (long_bounds ht (by linarith : 0.6255 ≤ p) hm).1
  have hj' : 1 ≤ (longLength T p m : ℝ) := by exact_mod_cast hj
  have ht' : 0 < T := by linarith
  have hp : 0 < D T p m := by unfold D; positivity
  have hc : 0 < fifthConstant / deltaConstant^(4/15:ℝ) := by
    unfold fifthConstant deltaConstant
    positivity
  have hd := long_width ht lo hi ml hm
  rw [mul_assoc, ← le_inv_mul_iff₀ hc] at hd
  have hpow := Real.one_le_rpow hj' (by positivity : 0 ≤ η/57)
  have hmul := le_mul_of_one_le_right (by linarith : 0 ≤ K) hpow
  refine level_of_separation_eps hj ⟨by linarith, hp, by unfold longDelta D'; positivity,
    hk.trans hmul, ?_⟩ ho
  exact hd.trans (mul_le_mul_of_nonneg_right (hk'.trans hmul) hp.le)

theorem outer_estimate (wa : Wang.Proposition21) (src : ProjectedLevels) :
  ∀ η : ℝ, 0 < η → ∃ K : ℝ, 1 ≤ K ∧ minConstant ≤ K ∧
    ∀ T : ℝ, 4 ≤ T → ∀ b : Block T, middleRange b.p b.m →
      4*D T b.p b.m ≤ 1 → let J := longLength T b.p b.m
      OuterEstimate J (D T b.p b.m) (longDelta T b.p b.m) (K*(J:ℝ)^η) := by
  intro η ep
  have e : 0 < η/3 := by positivity
  obtain ⟨C,hc,proj⟩ := src (η/3) e
  obtain ⟨W,wp,wang⟩ := Wang.padded_levels wa e
  let K := max (max (10000+2/η) minConstant) (max C (max (longCost C W) (25*C^2)))
  have a : 10000+2/η ≤ K := (le_max_left ..).trans (le_max_left ..)
  have m : minConstant ≤ K := (le_max_right ..).trans (le_max_left ..)
  have c : C ≤ K := (le_max_left ..).trans (le_max_right ..)
  have k : max (longCost C W) (25*C^2) ≤ K := (le_max_right ..).trans (le_max_right ..)
  have hK : 10000 ≤ K := by linarith only [a,show 0 < 2/η by positivity]
  refine ⟨K,by linarith,m,?_⟩
  intro T ht b hr hu J
  have tp : 0 < T := by linarith
  have jp : 0 < J := (long_bounds (by linarith : 1 ≤ T)
    (by linarith only [hr.1] : 0.6255 ≤ b.p) (b.parameters ht).1).1
  have j1 : 1 ≤ (J:ℝ) := by exact_mod_cast jp
  have dp : 0 < D T b.p b.m := by unfold D; positivity
  have up := Real.one_le_rpow j1 e.le
  have costs := cost_bounds hc up c ((le_max_left ..).trans k) ((le_max_right ..).trans k)
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg (α:=ℝ) J),
    show η/3*(↑(3:ℕ):ℝ) = η by push_cast; ring] at costs
  have ks : 10000 ≤ K*(J:ℝ)^η := hK.trans
    (le_mul_of_one_le_right (by linarith) (Real.one_le_rpow j1 ep.le))
  have dd : 0 < longDelta T b.p b.m := by unfold longDelta D'; positivity
  refine Whitney.outer (room jp dd ep (by linarith only [a]))
    (cap_room (by linarith) hr (b.parameters ht).1 ks) dp ?_
  exact separated_of_projections jp dp (by unfold longDelta D'; positivity) hu
    (mul_pos wp (zero_lt_one.trans_le up)) (one_le_mul_of_one_le_of_one_le hc up)
    costs.1 costs.2.1 costs.2.2 (wang J _ dp hu) (proj T ht b hr hu)

end GaussCircle.Dual.Longer
