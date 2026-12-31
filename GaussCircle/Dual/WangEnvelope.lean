module

public import GaussCircle.Dual.WangCaps
public import GaussCircle.Dual.WangEndpoint
public import GaussCircle.Dual.WangMesh

/-! [Wa, Proposition 2.1] in degree five from the localized envelope
inequalities. Only one fixed short-interval exponent is used at a time.
The interval mesh, number of scales and endpoint losses are included. -/
set_option maxHeartbeats 1100000
@[expose] public noncomputable section
namespace GaussCircle.Dual.Wang
open Sieve.Separation.Whitney

/-- The application of [JO, Lemmas 12.3 and 12.4] with a common cutoff.
The transfer from the Euclidean estimates to these data remains part of
the hypothesis. There is no estimate for the output tails in this input. -/
def EnvelopeInput : Prop :=
  ∀ σ : ℝ, 0 ≤ σ → σ ≤ 4 → ∀ η : ℝ, 0 < η → ∃ K : ℝ, 1 ≤ K ∧
    ∀ J : ℕ, 0 < J → ∀ b : Fin J → ℂ, (∀ k, ‖b k‖ ≤ 1) →
      (∀ k, k.val+1 = J → b k = 0) →
        ∃ (a : ℕ) (w : Five → ℝ), CapsAt b a w ((J:ℝ)^(-σ)/4) (K*(J:ℝ)^η)

theorem fixed_of_envelope (src : EnvelopeInput) : FixedFive := by
  intro σ hσ hs η he
  let δ := η/15
  have dp : 0 < δ := by unfold δ; positivity
  obtain ⟨K,hk,cap⟩ := src σ hσ hs δ dp
  let B := 32+2/δ
  have b1 : 1 ≤ B := by unfold B; linarith [show 0 < 2/δ by positivity]
  have k1 : 1 ≤ B*K^14 := one_le_mul_of_one_le_of_one_le b1 (one_le_pow₀ hk)
  refine ⟨2^30*(B*K^14),one_le_mul_of_one_le_of_one_le (by norm_num) k1,?_⟩
  intro J hj
  have j1 : (1:ℝ) ≤ J := by exact_mod_cast hj
  have jp := zero_lt_one.trans_le j1
  have rad : 0 < (J:ℝ)^(-σ)/4 := by positivity
  have u := Real.one_le_rpow j1 dp.le
  have L := one_le_mul_of_one_le_of_one_le hk u
  have count := (room hj (by norm_num : (0:ℝ) < 1) dp (le_refl B)).count
  have lift : ((depth J:ℝ)+1)*(K*(J:ℝ)^δ)^14 ≤ B*K^14*(J:ℝ)^η := by
    refine (mul_le_mul_of_nonneg_right count (by positivity :
      0 ≤ (K*(J:ℝ)^δ)^14)).trans_eq ?_
    rw [mul_pow,← Real.rpow_mul_natCast jp.le,
      mul_mul_mul_comm,← Real.rpow_add jp]
    congr 2
    unfold δ
    push_cast
    ring
  rw [mul_assoc (2^30:ℝ)]
  apply five_of_high hj rad (one_le_mul_of_one_le_of_one_le k1 (Real.one_le_rpow j1 he.le))
  intro b hb last t ht
  obtain ⟨a,w,h⟩ := cap J hj b hb last
  have tp := (Real.sqrt_nonneg _).trans_lt ht
  exact (h.levels hj rad L ht).trans (mul_le_mul_of_nonneg_right lift (by positivity))

theorem prop21_of_envelope (src : EnvelopeInput) : Proposition21 :=
  prop21_of_fixed (fixed_of_envelope src)

end GaussCircle.Dual.Wang
