module

public import GaussCircle.SmallHPhase

/-! A uniform second derivative estimate for the harmonic prefix in (1). -/
@[expose] public noncomputable section
namespace GaussCircle.SmallH

open VanDerCorput

variable {T : ℝ} (b : Block T)

theorem indices_consecutive : Consecutive b.indices := by
  intro i j k hi hk hij hjk
  rw [b.mem_indices] at hi hk ⊢
  exact b.connected.out hi hk ⟨by exact_mod_cast hij, by exact_mod_cast hjk⟩

theorem indices_inside : Inside b.M b.indices := fun i hi => b.inside ((b.mem_indices i).mp hi)

theorem M_eq (hT : 4 ≤ T) : b.M = T ^ b.m :=
  (Real.rpow_logb (by linarith : 0 < T) (by linarith) b.Mpos).symm

theorem M_ge (hT : 4 ≤ T) : 1 ≤ b.M := by
  rw [M_eq b hT]
  obtain ⟨_, hp, hh⟩ := b.parameters hT
  unfold h at hh
  exact Real.one_le_rpow (by linarith) (by linarith)

theorem HT_eq (hT : 4 ≤ T) : b.H * T = T ^ (b.p + b.m) := by
  have ht : 0 < T := by linarith
  rw [Real.rpow_add ht, b.rho hT, ← M_eq b hT, div_mul_cancel₀ _ b.Mpos.ne']

theorem harmonics_card : (b.harmonics.card : ℝ) ≤ 2 * b.H := by
  refine (card_le_of_span (show 0 ≤ b.H by linarith [b.Hge]) ?_).trans (by linarith [b.Hge])
  intro i hi j hj _
  linarith [b.prefix_hi, ((b.mem_harmonics i).mp hi).1, ((b.mem_harmonics j).mp hj).2]

/-- Pass from a single reciprocal sum to a block, retaining the original
denominator H even when the outer interval is a short prefix. -/
theorem block_of_reciprocal (hT : 4 ≤ T) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ (X c d : ℝ), b.H*T ≤ X → X ≤ 2*(b.H*T) → |c| ≤ 1 →
      ‖∑ i ∈ b.indices, e (X/(4*i+c) + d)‖ ≤ B) :
    b.S ≤ 2*B := by
  have hp : 0 < b.H := by linarith [b.Hge]
  have ht : 0 < T := by linarith
  have inner (j : ℤ) (hj : j ∈ b.harmonics) :
      ‖∑ i ∈ b.indices, e ((j : ℝ) * b.phase.eval T i)‖ ≤ B := by
    obtain ⟨c,d,hc,he⟩ := phase_form b.phase j T
    simp only [he]
    obtain ⟨hl,hu⟩ := (b.mem_harmonics j).mp hj
    apply h _ _ _ (mul_le_mul_of_nonneg_right hl ht.le) _ hc
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hu.le.trans b.prefix_hi) ht.le
  unfold Block.S
  refine (mul_le_mul_of_nonneg_left (norm_sum_le_of_le b.harmonics inner) (by positivity)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (harmonics_card b) hB)
    (by positivity : 0 ≤ 1/b.H)).trans_eq ?_
  field_simp

theorem block_second (hT : 4 ≤ T) : b.S ≤ 800000 * T ^ (b.p/2) := by
  have ht : 0 < T := by linarith
  have hh : 0 < b.H := by linarith [b.Hge]
  have hu : 0 < b.H*T := by positivity
  let D := T ^ (b.p/2 - b.m)
  have hd : 0 < D := by unfold D; positivity
  have hD : D^2 = b.H*T/b.M^3 := by
    unfold D
    rw [HT_eq b hT, M_eq b hT, ← Real.rpow_mul_natCast ht.le, ← Real.rpow_mul_natCast ht.le,
      ← Real.rpow_sub ht]
    congr 1
    push_cast
    ring
  have hm : b.M * D = T ^ (b.p/2) := by
    unfold D
    rw [M_eq b hT, ← Real.rpow_add ht, add_sub_cancel]
  have hi : D⁻¹ ≤ T ^ (b.p/2) := by
    unfold D
    rw [← Real.rpow_neg ht.le]
    obtain ⟨hm', _, hh'⟩ := b.parameters hT
    unfold h at hh'
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hb : 0 ≤ 400000 * T ^ (b.p/2) := by positivity
  refine (block_of_reciprocal b hT hb ?_).trans_eq (by ring)
  intro X c d hx hX hc
  have hf := curved_reciprocal (M_ge b hT) hc (indices_inside b) hu hx hX hD d
  have hs := Curved.bound (M_ge b hT) (indices_inside b) (indices_consecutive b) hd hf
  rw [hm] at hs
  linarith

theorem block_second_theta (hT : 4 ≤ T) (hp : b.p ≤ 13/21) : b.S ≤ 800000 * T ^ θ := by
  refine (block_second b hT).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by linarith) ?_) (by norm_num))
  unfold θ
  linarith

end GaussCircle.SmallH
