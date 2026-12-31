module

public import GaussCircle.Dual.Application

/-! End-to-end dual estimate in the two-interval part of §7.2. -/
set_option maxHeartbeats 1200000
@[expose] public noncomputable section
namespace GaussCircle.Dual
open Finset

def rowSum (T ω : ℝ) (H : ℕ) (l u : ℕ → ℕ) (a : ℕ → ℂ) :=
  ∑ i ∈ Ico H (2*H), a i * ∑ q ∈ Ico (l i) (u i), row T ω i q

/-- The dual term in the display on p. 26 under the uniform level
estimate and three-coordinate arithmetic pair bound. The constant is
chosen before T, the block, the phase shift, the clips or weights. -/
theorem middle {K A η : ℝ} (hk : 1 ≤ K) (ha : 0 < A) (he : 0 ≤ η) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T : ℝ} (b : Block T) {H : ℕ} (ω : ℝ), 4 ≤ T →
      b.H = H → 0.639 ≤ b.p → b.p ≤ 9/14 → 0.4946 ≤ b.m →
      let J := sixthLength T b.p b.m
      let Q := band (T^(b.p-b.m))
      Sieve.LevelEstimate J (D T b.p b.m) (delta T b.p b.m) (K*(J : ℝ)^η) →
      (pairs J T ω (sites H Q) : ℝ) ≤ A*T^(2*b.p-1+η) →
      ∀ (l u : ℕ → ℕ) (a : ℕ → ℂ), (∀ i, ‖a i‖ ≤ 1) →
        (∀ i ∈ Ico H (2*H), Ico (l i) (u i) ⊆ Q) →
        T^(b.m-h b.p b.m-b.p/2) * ‖rowSum T ω H l u a‖ ≤
          C*T^(sievePower b.p b.m + 2*η) := by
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
  have hJ := (sixth_bounds ht (by linarith : 0.6255 ≤ b.p) hm).1
  have hd' : 0 ≤ D' T b.p b.m := by have := R.t; unfold D'; positivity
  have hbox := fun s (hs : s ∈ sites H Q) => R.box ω hs
  have hpop := population ht (by linarith) R
  have hrows := sieve R.t.le hJ he hd' (by norm_num : (0:ℝ) < 100^7*2^7)
    (band_pos R.u) (fun _ hs => sixth_scale ht (by linarith) hm R hs)
    (lower_width ht hl hu hml hm) hlev hbox hp l u a ha' incl
  exact (mul_le_mul_of_nonneg_left hrows (Real.rpow_nonneg R.t.le _)).trans
    (price ht hl hu hml hm he hH hpop.1 hpop.2 ha hc (by have := R.t; positivity) le_rfl)

end GaussCircle.Dual
