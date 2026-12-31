module

public import GaussCircle.CubicFixedWindow
public import GaussCircle.CubicFixedBound
public import GaussCircle.Branches

/-! Application to every weighted row and then to the disk blocks.
Only the single ordinary Weyl sum estimate is used in the cubic range. -/
set_option maxHeartbeats 1100000
@[expose] public noncomputable section
namespace GaussCircle.Cubic.Fixed
open Finset

theorem rows (src : Estimate) :
    ∃ A : ℝ, 0 < A ∧ ∀ {T : ℝ} (b : Block T) {H : ℕ}, 4 ≤ T → b.H = H →
      9/14 ≤ b.p → 1/2 - 9*b.p/56 ≤ b.m → b.m ≤ m₀ b.p →
        Dual.RowBound b H (A*T^θ) := by
  obtain ⟨K,hk,hmoment⟩ := scaled src
  refine ⟨total K, total_pos hk, ?_⟩
  intro T b H hT hH lo ml mh ω _ l u a ha incl
  have ht : 1 ≤ T := by linarith
  have hi := (b.parameters hT).2.1
  have R := Dual.of_block b hT hH
  have ht' := R.t
  have hh : (H:ℝ) = T^(h b.p b.m) := by
    rw [← hH,h,add_comm,Real.rpow_sub R.t,Real.rpow_one,← SmallH.HT_eq b hT,
      mul_div_cancel_right₀ _ R.t.ne']
  have hj := (Dual.cubic_bounds ht lo mh).1
  have hj' : 0 < (Dual.cubicLength T b.p b.m:ℝ) := by exact_mod_cast hj
  have hk' := zero_lt_one.trans_le hk
  have hr := pairRatio_nonneg T b.p b.m
  have pref := prefix_rescaled q_ge ht lo mh hh R ω (by positivity :
    0 < K*T^(cost b.p b.m)) (hmoment ht lo mh)
  have est := Dual.rows_of_prefix (k := .three) R.t.le hj (by norm_num : (0:ℝ) < 100^4*1^4)
    (by positivity) (Dual.band_pos R.u) (fun _ hs => Dual.cubic_scale ht lo mh R hs)
    pref l u a ha incl
  apply le_trans _ (scale_rows ht lo hi ml mh hh hk)
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg ht'.le _)
  apply est.trans_eq
  congr 1
  unfold variation
  field_simp

theorem blocks (src : Estimate) : CubicRange := by
  intro ε he
  obtain ⟨A,ha,est⟩ := rows src
  refine ⟨52428800000+1568*A,by positivity,?_⟩
  intro T hT b H hh lo ml mh
  apply Dual.block_of_rows b hT hh (by unfold θ; linarith [(b.parameters hT).2.1]) he.le
  intro ω hω l u a ha' incl
  exact (est b hT hh lo ml mh ω hω l u a ha' incl).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)) ha.le)

end GaussCircle.Cubic.Fixed
