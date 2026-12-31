module

public import GaussCircle.CubicSievePrefix

/-! §7.3, the cubic sieve for dual rows. The only analytic premise is
the fixed-exponent critical moment of a cubic sum on a rectangular box.
First retain the full ordered pair factor of (46), then apply Lemma 8's
arithmetic estimate to obtain the uniform bound at θ+ε. -/
set_option maxHeartbeats 1200000
@[expose] public noncomputable section
namespace GaussCircle.Cubic
open Finset Real

private theorem scale_rows {T p m η K : ℝ} {H : ℕ}
    (ht : 1 ≤ T) (lo : 9/14 ≤ p) (hi : p ≤ 29/42) (ml : 1/2 - 9*p/56 ≤ m) (mh : m ≤ m₀ p)
    (hh : (H:ℝ) = T^(h p m)) (he : 0 < η) (hk : 1 ≤ K) :
    T^(m-h p m-p/2) *
      (2*H*J T p m + variation*10*(H*T^(p-m)) *
        ((K*T^(2*(η/2))*T^(max (-lam p m) 0))*pairRatio T p m)^(1/qStar p m)) ≤
    (2+variation*10*K)*T^η * rhs46 T p m (1/(J T p m)^2) (2/(J T p m)^3) := by
  let e := m-h p m-p/2
  let X := T^(max (-lam p m) 0)*pairRatio T p m
  let a := 1/qStar p m
  let C := 2+variation*10*K
  have ht' : 0 < T := by linarith
  have hk' : 0 < K := by linarith
  have hv : 0 < variation := by unfold variation; positivity
  have hc : 2 ≤ C := le_add_of_nonneg_right (by positivity)
  have hX : 0 ≤ X := mul_nonneg (by positivity) (pairRatio_nonneg _ _ _)
  have hq := order_bound lo hi ml mh
  have hq' : 0 < qStar p m := by linarith
  have hη := Real.one_le_rpow ht he.le
  have hka : 1 ≤ K*T^η := one_le_mul_of_one_le_of_one_le hk hη
  have hroot : ((K*T^(2*(η/2))*T^(max (-lam p m) 0))*pairRatio T p m)^a ≤
      K*T^η * X^a := by
    rw [show 2*(η/2) = η by ring, mul_assoc (K*T^η),
      Real.mul_rpow (by positivity : 0 ≤ K*T^η) hX]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le hka
      (show a ≤ 1 from (div_le_iff₀ hq').mpr (by linarith))) (by positivity)
  have hend : T^e * (2*H*J T p m) ≤ C*T^η * T^(p/4) := by
    have hJ : J T p m ≤ T^(x p m) := (Dual.cubic_bounds ht lo mh).2.2
    have htwo : 2 ≤ C*T^η := hc.trans (le_mul_of_one_le_right (by linarith) hη)
    calc
      _ ≤ T^e * (2*H*T^(x p m)) := by gcongr
      _ = 2*T^(p/4) := by
        rw [hh, show p/4 = e + (h p m + x p m) by unfold e x; ring,
          Real.rpow_add ht' e, Real.rpow_add ht' (h p m)]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right htwo (by positivity)
  have heq : T^e * (H*T^(p-m)) = T^(p/2) := by
    rw [hh, ← Real.rpow_add ht', ← Real.rpow_add ht',
      show e + (h p m + (p-m)) = p/2 by unfold e; ring]
  rw [mul_add, rhs46, mul_add]
  refine add_le_add hend ?_
  calc
    _ ≤ T^e * (variation*10*(H*T^(p-m)) * (K*T^η * X^a)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hroot (by positivity)) (by positivity)
    _ = (variation*10*K)*T^η * (T^(p/2) * X^a) := by rw [← heq]; ring
    _ ≤ C*T^η * (T^(p/2) * X^a) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2)) (by positivity)) (by positivity)

/-- The row contribution in (46) with the actual tolerances 1/J² and
1/J³. In rhs46 the second tolerance doubles since G = 2 A₃. -/
theorem rows46 (gm : Moment) {η : ℝ} (he : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T : ℝ} (b : Block T) {H : ℕ} (ω : ℝ), 4 ≤ T →
      b.H = H → 9/14 ≤ b.p → 1/2 - 9*b.p/56 ≤ b.m → b.m ≤ m₀ b.p →
      ∀ (l u : ℕ → ℕ) (a : ℕ → ℂ), (∀ i, ‖a i‖ ≤ 1) →
        (∀ i ∈ Ico H (2*H), Ico (l i) (u i) ⊆ Dual.band (T^(b.p-b.m))) →
        T^(b.m-h b.p b.m-b.p/2) * ‖Dual.rowSum T ω H l u a‖ ≤
          C*T^η * rhs46 T b.p b.m (1/(J T b.p b.m)^2) (2/(J T b.p b.m)^3) := by
  obtain ⟨K,hk,est⟩ := raw_rows gm (half_pos he)
  have hk' : 0 < K := by linarith
  refine ⟨2+variation*10*K, by unfold variation; positivity, ?_⟩
  intro T b H ω hT hH lo ml mh l u a ha incl
  have ht : 0 < T := by linarith
  have hh : (H:ℝ) = T^(h b.p b.m) := by
    rw [← hH,h,add_comm,Real.rpow_sub ht,Real.rpow_one,← SmallH.HT_eq b hT,
      mul_div_cancel_right₀ _ ht.ne']
  exact (mul_le_mul_of_nonneg_left (est b ω hT hH lo ml mh l u a ha incl)
    (Real.rpow_nonneg ht.le _)).trans
      (scale_rows (by linarith) lo (b.parameters hT).2.1 ml mh hh he hk)

/-- Lemma 8 for all weighted, clipped dual rows, uniformly in the phase.
The pair estimate and the small power absorbing its logarithm are included. -/
theorem rows (gm : Moment) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T : ℝ} (b : Block T) {H : ℕ} (ω : ℝ), 4 ≤ T →
      b.H = H → 9/14 ≤ b.p → 1/2 - 9*b.p/56 ≤ b.m → b.m ≤ m₀ b.p →
      ∀ (l u : ℕ → ℕ) (a : ℕ → ℂ), (∀ i, ‖a i‖ ≤ 1) →
        (∀ i ∈ Ico H (2*H), Ico (l i) (u i) ⊆ Dual.band (T^(b.p-b.m))) →
        T^(b.m-h b.p b.m-b.p/2) * ‖Dual.rowSum T ω H l u a‖ ≤ C*T^(θ+ε) := by
  let η := ε/2
  have he : 0 < η := half_pos hε
  obtain ⟨A,ha,est⟩ := rows46 gm he
  have hc : 0 < 1+spacingConstant 1 := by linarith [spacingConstant_ge (C := 1) le_rfl]
  refine ⟨A*(1+spacingConstant 1)*(1+η⁻¹), by positivity, ?_⟩
  intro T b H ω hT hH lo ml mh l u a ha' incl
  have ht : 1 ≤ T := by linarith
  have ht' : 0 < T := by linarith
  have hi := (b.parameters hT).2.1
  have hl : 1+log T ≤ (1+η⁻¹)*T^η := by
    have h := Real.log_le_sub_one_of_pos (show 0 < T^η by positivity)
    rw [Real.log_rpow ht'] at h
    have h' : log T ≤ η⁻¹*T^η := (le_inv_mul_iff₀ he).mpr (by linarith)
    linarith [Real.one_le_rpow ht he.le]
  have h46 := estimate46 ht lo hi ml mh (C := 1) le_rfl
    (by positivity : 0 ≤ 1/(J T b.p b.m)^2) le_rfl
    (by rw [mul_one] : 2/(J T b.p b.m)^3 ≤ 2*1/(J T b.p b.m)^3)
  apply (est b ω hT hH lo ml mh l u a ha' incl).trans
  apply (mul_le_mul_of_nonneg_left h46 (by positivity : 0 ≤ A*T^η)).trans
  calc
    _ ≤ A*T^η * ((1+spacingConstant 1)*((1+η⁻¹)*T^η)*T^(cubic b.p b.m)) := by gcongr
    _ = A*(1+spacingConstant 1)*(1+η⁻¹)*T^(cubic b.p b.m + ε) := by
      rw [Real.rpow_add ht', show ε = η+η by unfold η; ring, Real.rpow_add ht' η η]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ht
      (by linarith [cubic_lt lo hi mh])) (by positivity)

end GaussCircle.Cubic
