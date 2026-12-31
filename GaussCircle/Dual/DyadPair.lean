module

public import GaussCircle.Dual.Monomial
public import GaussCircle.Dual.DyadSplit
public import GaussCircle.SmallHSaddle

/-! The actual derivative scale on each dual dyad and the cost of the
bounded parameter ranges omitted in the asymptotic calculation. -/
set_option maxHeartbeats 1000000
@[expose] public noncomputable section
namespace GaussCircle.Dual
open Real Finset

private theorem scale_bounds {N M U X : ℝ} (hm : 4 ≤ M) (hu : 0 < U)
    (hx : M^2*U ≤ X) (hX : X ≤ 2*(M^2*U)) (hl : U/200 ≤ N) (hr : N ≤ 2*U) :
    √N ≤ √X/2 ∧ M/4 ≤ √X/2/√(2*N) ∧ √X/2/√N ≤ 10*M := by
  have hN : 0 < N := by linarith
  have hM : 0 < M := by linarith
  have xp : 0 < X := lt_of_lt_of_le (by positivity) hx
  refine ⟨?_,(le_div_iff₀ (by positivity)).mpr ?_,(div_le_iff₀ (by positivity)).mpr ?_⟩
  · apply le_of_sq_le_sq _ (by positivity)
    rw [div_pow,sq_sqrt hN.le,sq_sqrt xp.le]
    linarith [mul_le_mul_of_nonneg_right (by nlinarith : 16 ≤ M^2) hu.le]
  · apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,div_pow,div_pow,sq_sqrt (by positivity),sq_sqrt xp.le]
    linarith [mul_le_mul_of_nonneg_left hr (sq_nonneg M)]
  · apply le_of_sq_le_sq _ (by positivity)
    rw [div_pow,mul_pow,mul_pow,sq_sqrt xp.le,sq_sqrt hN.le]
    linarith [mul_le_mul_of_nonneg_left hl (sq_nonneg M)]

theorem dyad_pair {κ ℓ : ℝ} (ep : ExponentPair κ ℓ) (hk : 0 ≤ κ) (hl : 0 ≤ ℓ)
    {η : ℝ} (he : 0 < η) :
    ∃ D : ℝ, 0 < D ∧ ∀ M U X ω : ℝ, 1 ≤ M → 1 ≤ U → U ≤ M^2 →
      M^2*U ≤ X → X ≤ 2*(M^2*U) → |ω| ≤ 1/4 → ∀ l u : ℕ, Ico l u ⊆ band U →
      ‖∑ q ∈ Ico l u, e (√(X*q)-ω*q)‖ ≤ D*M^(κ+η)*U^(ℓ+η) := by
  obtain ⟨c,A,hc,ha,est⟩ := ep η he
  let D := 9*A*10^(κ+η)*2^(ℓ+η)
  let L := 200+4+c⁻¹
  have hd : 0 < D := by unfold D; positivity
  have hL : 200 ≤ L := by unfold L; have := inv_pos.mpr hc; linarith
  refine ⟨D+3*L^2,by positivity,?_⟩
  intro M U X ω hm hu hU hx hX hω l u hi
  have mp : 0 < M := by linarith
  have up : 0 < U := by linarith
  have xp : 0 < X := lt_of_lt_of_le (by positivity) hx
  have hκη := add_nonneg hk he.le
  have hℓη := add_nonneg hl he.le
  by_cases small : U ≤ L^2
  · have ht := norm_sum_le_of_le (Ico l u)
      (fun q _ => (VanDerCorput.norm_e (√(X*q)-ω*q)).le)
    rw [sum_const,nsmul_eq_mul,mul_one] at ht
    have hn := (Nat.cast_le.mpr (card_le_card hi)).trans (band_card hu).2
    apply ht.trans
    apply le_trans _ (le_mul_of_one_le_right (by positivity) (one_le_rpow hu hℓη))
    apply le_trans _ (le_mul_of_one_le_right (by positivity) (one_le_rpow hm hκη))
    linarith
  have hp : L ≤ M := by nlinarith
  have hcu : 1 ≤ c*M := by
    have hci : c⁻¹ ≤ M := by unfold L at hp; linarith
    linarith [(inv_le_iff_one_le_mul₀ hc).mp hci]
  have ub : 200 ≤ U := by nlinarith
  have md : 4 ≤ M := by linarith
  let B := A*(10*M)^(κ+η)*(2*U)^(ℓ+η)
  have bp : 0 ≤ B := by unfold B; positivity
  apply le_trans (b := 9*B)
  · apply band_split up bp _ _ hi
    intro N hlo hhi i j h
    have np : 1 ≤ N := by linarith
    obtain ⟨hn,hn',hn''⟩ := scale_bounds md up hx hX hlo hhi
    have hsc : 1/4 ≤ c*(√X/2/√(2*N)) := by
      linarith only [hcu,mul_le_mul_of_nonneg_left hn' hc.le]
    have hs := est N (√X/2) _ np hn
      (close_shifted (by linarith : 0 < N) hc hω hsc) i j h
    simp only [shifted,← Real.sqrt_mul xp.le] at hs
    apply hs.trans
    unfold B
    gcongr
  · unfold B D
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 10) mp.le,
      Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) up.le]
    nlinarith only [show 0 ≤ L^2*M^(κ+η)*U^(ℓ+η) by positivity]

end GaussCircle.Dual
