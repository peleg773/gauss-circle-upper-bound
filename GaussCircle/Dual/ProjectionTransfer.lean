module

public import GaussCircle.Dual.CapTransfer
public import GaussCircle.WhitneyProjection

/-! Apply Wang's Proposition 2.1 again at the lengths of the Whitney
intervals in §6. The three losses from the level estimate, localization
and projection are each taken with one third of the allowed exponent. -/
set_option maxHeartbeats 1400000
@[expose] public noncomputable section
namespace GaussCircle.Dual
open Sieve.Separation.Whitney

def ProjectedLevels : Prop :=
  ∀ η : ℝ, 0 < η → ∃ C : ℝ, 1 ≤ C ∧
    ∀ T : ℝ, 4 ≤ T → ∀ b : Block T, middleRange b.p b.m →
      4*D T b.p b.m ≤ 1 → let J := sixthLength T b.p b.m
      Projected J (D T b.p b.m) (delta T b.p b.m) (C*(J:ℝ)^η)

theorem Wang.padded_levels (wa : Wang.Proposition21) {η : ℝ} (e : 0 < η) :
    ∃ W : ℝ, 0 < W ∧ ∀ (J : ℕ) (D : ℝ), 0 < D → 4*D ≤ 1 →
      ∀ i : Fin (depth J), D^(-(1/4:ℝ)) ≤ J*mesh i.val →
        Wang.FiveLevels (Wang.pad (J*mesh i.val)) D (W*(J:ℝ)^η) := by
  obtain ⟨C,hc,src⟩ := wa η e
  have cp := zero_lt_one.trans_le hc
  refine ⟨C*(3:ℝ)^η,by positivity,?_⟩
  intro J D dp du i h
  let M := Wang.pad (J*mesh i.val)
  obtain ⟨mp,_,mu,md⟩ := Wang.pad_bounds dp du h
  have mj : (M:ℝ) ≤ 3*J := mu.trans (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_right (by positivity) (by
      unfold mesh
      exact (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num)))) (by norm_num))
  have cost : C*(M:ℝ)^η ≤ C*3^η*(J:ℝ)^η := by
    rw [mul_assoc,← Real.mul_rpow (by norm_num) (by positivity)]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) mj e.le) cp.le
  intro b hb t ht
  exact (src M mp D md du b hb t ht).trans
    (mul_le_mul_of_nonneg_right cost (by positivity))

private theorem cost_bounds {C W K u : ℝ} (cp : 1 ≤ C) (up : 1 ≤ u)
    (kc : C ≤ K) (kl : longCost C W ≤ K) (ks : 25*C^2 ≤ K) :
    C*u ≤ K*u^3 ∧ longCost (C*u) (W*u) ≤ K*u^3 ∧ 25*(C*u)^2 ≤ K*u^3 := by
  have kp := (zero_le_one.trans cp).trans kc
  refine ⟨mul_le_mul kc (le_self_pow₀ up (by decide)) (zero_le_one.trans up) kp,?_,?_⟩
  · rw [show longCost (C*u) (W*u) = longCost C W*u^3 by unfold longCost Wang.price; ring]
    exact mul_le_mul_of_nonneg_right kl (by positivity)
  · rw [mul_pow,← mul_assoc]
    exact mul_le_mul ks (pow_le_pow_right₀ up (by decide)) (by positivity) kp

theorem caps_of_projections (wa : Wang.Proposition21) (src : ProjectedLevels) :
    LocalizedCaps := by
  intro η ep
  have e : 0 < η/3 := by positivity
  obtain ⟨C,hc,proj⟩ := src (η/3) e
  obtain ⟨W,wp,wang⟩ := Wang.padded_levels wa e
  let K := max (max (10000+2/η) minConstant) (max C (max (longCost C W) (25*C^2)))
  have a : 10000+2/η ≤ K := (le_max_left ..).trans (le_max_left ..)
  have m : minConstant ≤ K := (le_max_right ..).trans (le_max_left ..)
  have c : C ≤ K := (le_max_left ..).trans (le_max_right ..)
  have k : max (longCost C W) (25*C^2) ≤ K := (le_max_right ..).trans (le_max_right ..)
  refine ⟨K,a,m,?_⟩
  intro T ht b hr hu J
  have tp : 0 < T := by linarith
  have jp : 0 < J := (sixth_bounds (by linarith : 1 ≤ T)
    (by linarith only [hr.1] : 0.6255 ≤ b.p) (b.parameters ht).1).1
  have j1 : 1 ≤ (J:ℝ) := by exact_mod_cast jp
  have dp : 0 < D T b.p b.m := by unfold D; positivity
  have up := Real.one_le_rpow j1 e.le
  have costs := cost_bounds hc up c ((le_max_left ..).trans k) ((le_max_right ..).trans k)
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg (α:=ℝ) J),
    show η/3*(↑(3:ℕ):ℝ) = η by push_cast; ring] at costs
  exact separated_of_projections jp dp (by unfold delta D'; positivity) hu
    (mul_pos wp (zero_lt_one.trans_le up)) (one_le_mul_of_one_le_of_one_le hc up)
    costs.1 costs.2.1 costs.2.2 (wang J _ dp hu) (proj T ht b hr hu)

end GaussCircle.Dual
