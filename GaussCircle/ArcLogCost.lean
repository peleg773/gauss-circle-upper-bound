module

public import GaussCircle.ArcMajorant

/-! Absorb the two completion logarithms and the angular logarithm. -/
@[expose] public noncomputable section
namespace GaussCircle.Arc.Horizontal
open Real

theorem absorb_cost (B η : ℝ) (hb : 1 ≤ B) (he : 0 < η) :
    ∃ A : ℝ, 0 < A ∧ ∀ T : ℝ, 4 ≤ T → ∀ L n : ℕ,
      (L : ℝ) ≤ B*T^2 → (n : ℝ) ≤ B*T^4 →
      logCost L * (1+Real.log ((n : ℝ)+3)) ≤ A*T^η := by
  let d := η/3
  have hd : 0 < d := by unfold d; positivity
  have hb' : 1 ≤ 18*B^2 := one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hb)
  have hl := Real.log_nonneg hb'
  let C := 1 + log (18*B^2) + 4/d
  have hc : 0 < C := by unfold C; positivity
  refine ⟨100*C^3, by positivity, ?_⟩
  intro T ht L n hL hn
  have ht' : 1 ≤ T := by linarith
  have tp := zero_lt_one.trans_le ht'
  -- All three arguments fit under the same quartic bound.
  have bound (x : ℝ) (hx : 1 ≤ x) (hu : x ≤ 18*B^2*T^4) :
      0 ≤ 1 + log x ∧ 1 + log x ≤ C*T^d := by
    refine ⟨add_nonneg zero_le_one (log_nonneg hx), ?_⟩
    have hm := log_le_log (zero_lt_one.trans_le hx) hu
    rw [log_mul (zero_lt_one.trans_le hb').ne' (by positivity), log_pow] at hm
    push_cast at hm
    have hconst := le_mul_of_one_le_right (show 0 ≤ 1 + log (18*B^2) by positivity)
      (Real.one_le_rpow ht' hd.le)
    calc
      1 + log x ≤ (1 + log (18*B^2))*T^d + 4*(T^d/d) := by
        linarith only [hm, hconst, Real.log_le_rpow_div tp.le hd]
      _ = C*T^d := by unfold C; ring
  have h1 : 1 ≤ B^2*T^4 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hb) (one_le_pow₀ ht')
  have hB : B ≤ B^2 := le_self_pow₀ hb (by decide)
  have hL' : (L : ℝ) ≤ B^2*T^4 :=
    hL.trans (mul_le_mul hB (pow_le_pow_right₀ ht' (by decide)) (by positivity) (by positivity))
  have hL2 : (L : ℝ)^2 ≤ B^2*T^4 := by
    have h := pow_le_pow_left₀ (Nat.cast_nonneg L) hL 2
    rwa [mul_pow, ← pow_mul, show 2*2 = (4 : ℕ) by decide] at h
  have hn' := hn.trans (mul_le_mul_of_nonneg_right hB (by positivity))
  obtain ⟨_, ha⟩ := bound (2*L+2) (by linarith only [Nat.cast_nonneg (α := ℝ) L])
    (by linarith only [hL', h1])
  obtain ⟨hb₀, hb₁⟩ := bound (2*((8*L^2 : ℕ) : ℝ)+2)
    (by linarith only [Nat.cast_nonneg (α := ℝ) (8*L^2)]) (by push_cast; linarith only [hL2, h1])
  obtain ⟨hn₀, hn₁⟩ := bound ((n : ℝ)+3) (by linarith only [Nat.cast_nonneg (α := ℝ) n])
    (by linarith only [hn', h1])
  unfold logCost
  calc
    _ ≤ (10*(C*T^d))*(10*(C*T^d))*(C*T^d) := by gcongr
    _ = 100*C^3*T^η := by
      rw [show η = d*(↑(3 : ℕ) : ℝ) by unfold d; push_cast; ring, Real.rpow_mul_natCast tp.le]
      ring

end GaussCircle.Arc.Horizontal
