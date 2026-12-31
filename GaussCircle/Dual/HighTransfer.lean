module

public import GaussCircle.Dual.HighEstimate
public import GaussCircle.Dual.HighTransform

/-! Verify the hypotheses for each retained displacement dyad of §7.2.
In particular the dual frequency rectangle is short even with the fixed
constants used for the explicit winding range. -/
set_option maxHeartbeats 1200000
@[expose] public noncomputable section
namespace GaussCircle.Dual.Pair.High

theorem short_eventually :
    ∃ L : ℝ, ∀ T : ℝ, L ≤ T →
      8*10^7*((2000*2^6)*T^(-(1/100):ℝ)) ≤ 1 := by
  have h := tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/100)
  have h' := (h.const_mul (2000*2^6)).const_mul (8*10^7)
  rw [mul_zero,mul_zero] at h'
  exact Filter.eventually_atTop.1 (h'.eventually (ge_mem_nhds zero_lt_one))

theorem frequency_bands (rs : RobertSargos) : FrequencyBands := by
  intro δ dp
  obtain ⟨A,ha,est⟩ := band_estimate row_transform rs dp
  obtain ⟨L,short⟩ := short_eventually
  refine ⟨A,max 1 L,ha,le_max_left ..,?_⟩
  intro T ht hl b H hh lo hi ml U ρ J v i _ r q _ ru _ qr l lq low high
  have hb : 1 ≤ T := by linarith
  have R : Rectangle T ρ U H := of_block b ht hh
  have S : Scales T ρ U J H := scales hb (block_height b ht hh) lo hi ml (b.parameters ht).1
  have hp : 1 ≤ (H:ℝ) := by exact_mod_cast (show 1 ≤ H from Nat.cast_pos.mp S.hp)
  have ut : U ≤ T := (le_mul_of_one_le_left R.u.le hp).trans S.size
  have rt : ρ ≤ T := Real.rpow_le_self_of_one_le hb (by linarith)
  have rp : 0 < r := zpow_pos (by norm_num) _
  have w : width ρ U J 6 ≤ T^(-(1/100):ℝ) := by
    apply (width_le R.t b.p b.m 6).trans
    apply Real.rpow_le_rpow_of_exponent_le hb
    push_cast
    unfold ξ
    linarith
  have sr : 8*10^7*r ≤ 1 := by
    apply le_trans _ (short T ((le_max_right ..).trans hl))
    exact mul_le_mul_of_nonneg_left
      (ru.trans (mul_le_mul_of_nonneg_left w (by norm_num))) (by norm_num)
  have qh : (q:ℝ) ≤ H*r := (div_le_one (mul_pos S.hp rp)).mp (qr.trans
    (Real.rpow_le_one_of_one_le_of_nonpos hb (by norm_num)))
  have g : Good T ρ U r H q l := ⟨R,ht,S.hp,S.hu,ut,rt,rp,sr,low,high,lq,qh⟩
  exact est g

end GaussCircle.Dual.Pair.High
