module

public import GaussCircle.Dual.WangRows

/-! Deduction of the first estimate on page 26 from the two cited inputs. -/
set_option maxHeartbeats 1000000
@[expose] public noncomputable section
namespace GaussCircle.Dual.Wang
open Finset

def Range (p m : ℝ) : Prop :=
  0.6255 ≤ p ∧ p ≤ 9/14 ∧ 1/12 ≤ h p m ∧ (m ≤ 0.4946 ∨ p ≤ 0.639)

theorem of_sources (wa : Lemma22) (count : FifthPairs) :
    ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧ ∀ T : ℝ, 4 ≤ T →
      ∀ (b : Block T) (H : ℕ), b.H = H → Range b.p b.m → b.S ≤ K*T^(θ+ε) := by
  intro ε hε
  let η := ε/2
  have he : 0 < η := by unfold η; positivity
  obtain ⟨A,ha,hcount⟩ := count η he
  obtain ⟨C,hc,hwa⟩ := wa η he
  let K := constant A C η
  have hk : 0 < K := by
    unfold K constant factor variationConstant deltaConstant fifthConstant ratioConstant
    positivity
  let F := 800000 * (4*fifthConstant)^20
  have hf : 0 < F := by unfold F fifthConstant; positivity
  refine ⟨max F (52428800000+1568*K),lt_of_lt_of_le hf (le_max_left _ _),?_⟩
  intro T hT b H hh hr
  obtain ⟨hl,hu,h₀,hor⟩ := hr
  have ht : 1 ≤ T := by linarith
  have ht' : 0 < T := by linarith
  have hm := (b.parameters hT).1
  by_cases hd : D T b.p b.m ≤ 1/4
  · apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    have hn : b.p-b.m ≤ θ := by unfold h at h₀; unfold θ; linarith
    apply block_of_rows b hT hh hn hε.le
    intro ω _ l u a hw hi
    let J := sixthLength T b.p b.m
    have R := of_block b hT hh
    have hH : (H:ℝ) = T^(h b.p b.m) := by
      rw [← hh,h,add_comm,Real.rpow_sub ht',Real.rpow_one,← SmallH.HT_eq b hT,
        mul_div_cancel_right₀ _ ht'.ne']
    have hj : 1 ≤ J := (sixth_bounds ht hl hm).1
    have hd' : 0 ≤ D' T b.p b.m := by unfold D'; positivity
    have hm' : 0 < D T b.p b.m := by unfold D; positivity
    have hp := hcount T hT b H hh hl hu h₀ ω
    have hb := prefix_bound hc hwa hj (lower ht hl hu hm h₀) hd hd'
      (fun _ hs => R.box ω hs) hp
    have hrows := rows_of_prefix (k := .six) ht'.le hj
      (by norm_num : (0:ℝ) < 100^7*2^7) (by unfold terms; positivity)
      (band_pos R.u) (fun _ hs => sixth_scale ht hl hm R hs) hb l u a hw hi
    have hpop := population ht (by linarith) R
    have hprice := normalized ht hl hu hm he.le h₀ hH hpop.1 hpop.2 ha hc
      (by positivity) (le_refl (A*T^(2*b.p-1+η)))
    apply (mul_le_mul_of_nonneg_left hrows (Real.rpow_nonneg ht'.le _)).trans
    exact hprice.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le ht (by unfold η; linarith [wang_le hu hm hor])) hk.le)
  · exact (wide b hT hl (le_of_not_ge hd)).trans (mul_le_mul (le_max_left _ _)
      (Real.rpow_le_rpow_of_exponent_le ht (by linarith)) (by positivity)
      (hf.le.trans (le_max_left _ _)))

end GaussCircle.Dual.Wang
