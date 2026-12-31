module

public import GaussCircle.Dual.LongGeometry
public import GaussCircle.Dual.LongPrices
public import GaussCircle.Dual.LongProjection

/-! The two estimates on the original blocks given the long-length count. -/
set_option maxHeartbeats 1500000
@[expose] public noncomputable section
namespace GaussCircle.Dual.Longer
open Finset Sieve.Separation Wang

def FifthPairs : Prop :=
  ∀ η : ℝ, 0 < η → ∃ A : ℝ, 0 < A ∧
    ∀ T : ℝ, 4 ≤ T → ∀ (b : Block T) (H : ℕ), b.H = H →
      0.6255 ≤ b.p → b.p ≤ 9/14 → 1/12 ≤ h b.p b.m → ∀ ω : ℝ,
        (pairs (longLength T b.p b.m) T ω (sites H (band (T^(b.p-b.m)))) : ℝ) ≤
          A*T^(2*b.p-1+η)

/-- The dual term in the display on p. 26 under the uniform level
estimate and three-coordinate arithmetic pair bound. The constant is
chosen before T, the block, the phase shift, the clips or weights. -/
theorem middle {K A η : ℝ} (hk : 1 ≤ K) (ha : 0 < A) (he : 0 ≤ η) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T : ℝ} (b : Block T) {H : ℕ} (ω : ℝ), 4 ≤ T →
      b.H = H → 0.639 ≤ b.p → b.p ≤ 9/14 → 0.4946 ≤ b.m →
      let J := longLength T b.p b.m
      let Q := band (T^(b.p-b.m))
      Sieve.LevelEstimate J (D T b.p b.m) (longDelta T b.p b.m) (K*(J : ℝ)^η) →
      (pairs J T ω (sites H Q) : ℝ) ≤ A*T^(2*b.p-1+η) →
      ∀ (l u : ℕ → ℕ) (a : ℕ → ℂ), (∀ i, ‖a i‖ ≤ 1) →
        (∀ i ∈ Ico H (2*H), Ico (l i) (u i) ⊆ Q) →
        T^(b.m-h b.p b.m-b.p/2) * ‖rowSum T ω H l u a‖ ≤
          C*T^(sieveExponent b.p b.m + 2*η) := by
  have cpos : 0 < fifthConstant / deltaConstant^(4/15:ℝ) := by
    unfold fifthConstant deltaConstant
    positivity
  obtain ⟨C,hc,sieve⟩ := sixth_rows cpos hk
  refine ⟨rowConstant A C η,rowConstant_pos ha hc η,?_⟩
  intro T b H ω hT hh hl hu hml J Q hlev hp l u a ha' incl
  have ht : 1 ≤ T := by linarith
  have hm := (b.parameters hT).1
  have R := of_block b hT hh
  have hH : (H:ℝ) = T^(h b.p b.m) := by
    rw [← hh,h,add_comm,Real.rpow_sub R.t,Real.rpow_one,← SmallH.HT_eq b hT,
      mul_div_cancel_right₀ _ R.t.ne']
  have hJ := (long_bounds ht (by linarith : 0.6255 ≤ b.p) hm).1
  have hd' : 0 ≤ D' T b.p b.m := by have := R.t; unfold D'; positivity
  have hbox := fun s (hs : s ∈ sites H Q) => R.box ω hs
  have hpop := population ht (by linarith) R
  have hrows := sieve R.t.le hJ he hd' (by norm_num : (0:ℝ) < 100^7*2^7)
    (band_pos R.u) (fun _ hs => long_scale ht (by linarith) hm R hs)
    (long_width ht hl hu hml hm) hlev hbox hp l u a ha' incl
  exact (mul_le_mul_of_nonneg_left hrows (Real.rpow_nonneg R.t.le _)).trans
    (price ht hl hu hml hm he hH hpop.1 hpop.2 ha hc (by have := R.t; positivity) le_rfl)

theorem middle_result (wa : Wang.Proposition21) (levels : ProjectedLevels) (count : FifthPairs) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 4 ≤ T →
      ∀ (b : Block T) (H : ℕ), b.H = H → middleRange b.p b.m →
        b.S ≤ C*T^(θ+ε) := by
  intro ε hε
  let η := ε/2
  have he : 0 < η := by unfold η; positivity
  obtain ⟨K,hk,hk',hl⟩ := outer_estimate wa levels (η/57) (by positivity)
  obtain ⟨A,ha,hcount⟩ := count η he
  have hloss : 1 ≤ levelLoss K := by
    unfold levelLoss
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hk)) (by norm_num)
  obtain ⟨C,hc,hd⟩ := middle hloss ha he.le
  let F := 800000 * (4*fifthConstant)^20
  have fp : 0 < F := by unfold F fifthConstant; positivity
  refine ⟨max F (52428800000+1568*C),lt_of_lt_of_le fp (le_max_left _ _),?_⟩
  intro T hT b H hh hr
  have ht : 1 ≤ T := by linarith
  have hm := (b.parameters hT).1
  by_cases hw : 4*D T b.p b.m ≤ 1
  case neg =>
    exact (Wang.wide b hT (by linarith only [hr.1]) (by linarith)).trans
      (mul_le_mul (le_max_left _ _) (Real.rpow_le_rpow_of_exponent_le ht (by linarith))
        (by positivity) (fp.le.trans (le_max_left _ _)))
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  apply block_of_rows b hT hh (by unfold θ; linarith [hr.2.1,hr.2.2]) hε.le
  intro ω _ l u a ha' hi
  have hlev := level_input ht hr hm he hk hk' (hl T hT b hr hw)
  have hr' := hd b ω hT hh hr.1 hr.2.1 hr.2.2 hlev
    (hcount T hT b H hh (by linarith [hr.1]) hr.2.1 (by unfold h; linarith [hr.1,hr.2.2]) ω) l u a ha' hi
  have hθ := sieve_le hr.2.1 hm
  exact hr'.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le ht (by unfold η; linarith)) hc.le)

theorem wang_result (wa : Wang.Lemma22) (count : FifthPairs) :
    ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧ ∀ T : ℝ, 4 ≤ T →
      ∀ (b : Block T) (H : ℕ), b.H = H → Wang.Range b.p b.m → b.S ≤ K*T^(θ+ε) := by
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
    let J := longLength T b.p b.m
    have R := of_block b hT hh
    have hH : (H:ℝ) = T^(h b.p b.m) := by
      rw [← hh,h,add_comm,Real.rpow_sub ht',Real.rpow_one,← SmallH.HT_eq b hT,
        mul_div_cancel_right₀ _ ht'.ne']
    have hj : 1 ≤ J := (long_bounds ht hl hm).1
    have hd' : 0 ≤ D' T b.p b.m := by unfold D'; positivity
    have hm' : 0 < D T b.p b.m := by unfold D; positivity
    have hp := hcount T hT b H hh hl hu h₀ ω
    have jl : ((J:ℝ)^4)⁻¹ ≤ D T b.p b.m := by
      have j0 := (sixth_bounds ht hl hm).1
      have jj := compare ht b.p b.m
      apply le_trans _ (Wang.lower ht hl hu hm h₀)
      change ((longLength T b.p b.m : ℝ)^4)⁻¹ ≤ _
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr jj) _)
    have hb := Wang.prefix_bound hc hwa hj jl hd hd'
      (fun _ hs => R.box ω hs) hp
    have hrows := rows_of_prefix (k := .six) ht'.le hj
      (by norm_num : (0:ℝ) < 100^7*2^7) (by unfold terms; positivity)
      (band_pos R.u) (fun _ hs => long_scale ht hl hm R hs) hb l u a hw hi
    have hpop := population ht (by linarith) R
    have hprice := Longer.normalized ht hl hu hm he.le h₀ hH hpop.1 hpop.2 ha hc
      (by positivity) (le_refl (A*T^(2*b.p-1+η)))
    apply (mul_le_mul_of_nonneg_left hrows (Real.rpow_nonneg ht'.le _)).trans
    exact hprice.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le ht (by unfold η; linarith [wang_le hu hm hor])) hk.le)
  · exact (wide b hT hl (le_of_not_ge hd)).trans (mul_le_mul (le_max_left _ _)
      (Real.rpow_le_rpow_of_exponent_le ht (by linarith)) (by positivity)
      (hf.le.trans (le_max_left _ _)))

end GaussCircle.Dual.Longer
