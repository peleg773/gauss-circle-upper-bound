module

public import GaussCircle.ArcRowSum

/-! A uniform bound for the error in the third transform on a dyadic row. -/
@[expose] public noncomputable section
namespace GaussCircle.Arc.Third
open Real

theorem cost_uniform {B C : ℝ} (hB : 1 ≤ B) (hC : 2 ≤ C) :
    ∃ A : ℝ, 0 < A ∧ ∀ K L t ℓ u a : ℝ, 0 < K → 0 < L → 1 ≤ t → t^2 ≤ C*L →
      0 < a → a ≤ C*K → L/(C*t^2) ≤ size ℓ u a → size ℓ u a ≤ C*L →
      errorBound B ℓ u a ≤ A*(t*√(K/L) + log (2+L)) := by
  have bp := zero_lt_one.trans_le hB
  have cp : 0 < C := by linarith
  let P := 256 + B*(32*(1+C^2)+9*B)
  refine ⟨(65+200*P)*(4*C+1), by unfold P; positivity, ?_⟩
  intro K L t ℓ u a hK hL ht htL ha haK lo hi
  have tp := zero_lt_one.trans_le ht
  have vp : 0 < size ℓ u a := lt_of_lt_of_le (by positivity) lo
  have inv : 1 / size ℓ u a ≤ C*t^2/L := by
    rw [div_le_div_iff₀ vp hL, one_mul, mul_comm (C*t^2)]
    exact (div_le_iff₀ (by positivity)).mp lo
  have hp : price B (size ℓ u a) ≤ P := by
    have h : 1 / size ℓ u a ≤ C^2 := inv.trans (by
      rw [div_le_iff₀ hL, sq C, mul_assoc]
      exact mul_le_mul_of_nonneg_left htL cp.le)
    unfold price P
    gcongr
  have hw : √(a / size ℓ u a) ≤ C*(t*√(K/L)) := by
    refine sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    calc
      a / size ℓ u a = a*(1 / size ℓ u a) := (mul_one_div _ _).symm
      _ ≤ C*K*(C*t^2/L) := mul_le_mul haK inv (by positivity) (by positivity)
      _ = (C*(t*√(K/L)))^2 := by
        rw [mul_pow, mul_pow, sq_sqrt (by positivity)]
        ring
  have hl : 1/2 ≤ log (2+L) := by
    have h := log_le_sub_one_of_pos (show 0 < (2:ℝ)⁻¹ by norm_num)
    rw [log_inv] at h
    exact le_trans (by linarith only [h]) (log_le_log (by norm_num : (0:ℝ) < 2)
      (le_add_of_nonneg_right hL.le))
  have he : 0 < 2+extent ℓ u a := by unfold extent; positivity
  have he' : log (2+extent ℓ u a) ≤ 2*C-1 + log (2+L) := by
    have h : 2+extent ℓ u a ≤ 2*C*(2+L) := by
      unfold extent
      linarith only [hi,hC]
    refine (log_le_log he h).trans ?_
    rw [log_mul (by positivity) (by positivity)]
    exact add_le_add_left (log_le_sub_one_of_pos (by positivity)) _
  rw [errorBound, mul_assoc (65+200*P)]
  have hn : 0 ≤ log (2+extent ℓ u a) := log_nonneg (by unfold extent; linarith only [vp])
  refine mul_le_mul (by gcongr) ?_ (by unfold width; positivity) (by unfold P; positivity)
  unfold width
  linarith only [hw, he', mul_le_mul_of_nonneg_left hl cp.le,
    mul_nonneg (show 0 ≤ 3*C+1 by positivity) (show 0 ≤ t*√(K/L) by positivity)]

end GaussCircle.Arc.Third
