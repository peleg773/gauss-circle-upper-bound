module

public import GaussCircle.Bounds

/-! Section 7, equations (42), (48), (49). The parameter k is log_T t.
The spacing alternatives are the ones on p. 31. This file concerns their
exponents, without assuming that the indicated counts hold. -/
@[expose] public noncomputable section
namespace GaussCircle

def gap (p u : ℝ) := (8*p - 5)/35 - 16*u/105
def transform (p m u : ℝ) := m - (h p m + n p m u)/2

/-- Power before the extra moment loss, including the factor t in the norm.
u = 0 uses (II.6.3). Positive u uses the two terms of (II.6.4). -/
def sample (q p m u k : ℝ) : ℝ :=
  transform p m u +
    if u = 0 then 2*w p u/q + (-1 + 8/q)*k
    else 4*w p u/(3*q) + (-1 + 20/(3*q))*k +
      max (7*gap p u/3 - 2*k/3) 0 / q

theorem sample_decreases {q p m u k : ℝ} (hq : 8 ≤ q) (hk : 0 ≤ k) :
    sample q p m u k ≤ sample q p m u 0 := by
  have hq₀ : 0 < q := by linarith
  have h₁ : -1 + 8/q ≤ 0 := by
    have := (div_le_iff₀ hq₀).mpr (show 8 ≤ 1*q by linarith)
    linarith
  have h₂ : -1 + 20/(3*q) ≤ 0 := by
    have := (div_le_iff₀ (by linarith : 0 < 3*q)).mpr (show 20 ≤ 1*(3*q) by linarith)
    linarith
  have h₃ := div_le_div_of_nonneg_right (max_le_max
    (show 7*gap p u/3 - 2*k/3 ≤ 7*gap p u/3 - 2*0/3 by linarith) (le_refl (0:ℝ))) hq₀.le
  unfold sample
  split <;> linarith [mul_nonpos_of_nonpos_of_nonneg h₁ hk,
    mul_nonpos_of_nonpos_of_nonneg h₂ hk]

theorem sample_zero {q p m u : ℝ} (he : u ≤ edge p) :
    sample q p m u 0 = transform p m u +
      if u = 0 then 2*w p u/q else 4*w p u/(3*q) + (7*gap p u/3)/q := by
  unfold edge at he
  have hg : 0 ≤ 7*gap p u/3 := by unfold gap; linarith
  simp only [sample, mul_zero, add_zero, zero_div, sub_zero, max_eq_left hg]

def loss12 (p u : ℝ) := max (2*w p u - y p u/3) 0 / 4
def loss8 (p u : ℝ) := max (2*w p u - y p u/2) 0 / 4 + max (2*w p u - 9*y p u/16) 0 / 8
def loss10 (p u : ℝ) := w p u * momentLoss (v p u) / 10

theorem sample12 {p m u : ℝ} (he : u ≤ edge p) :
    sample 12 p m u 0 + loss12 p u = twelve p u := by
  rw [sample_zero he]
  have hr : max (2*w p u - y p u/3) 0 / 4 = max (6*w p u - y p u) 0 / 12 := by
    rw [max_def, max_def]
    split_ifs <;> linarith
  unfold loss12 twelve
  rw [hr]
  congr 1
  unfold transform h n gap w
  split
  · subst u; ring
  · ring

theorem sample8 {p m u : ℝ} (he : u ≤ edge p) :
    sample 8 p m u 0 + loss8 p u = eight p u := by
  rw [sample_zero he]
  unfold loss8 eight
  rw [show 2*w p u - y p u/2 = 3*p/2-1 by unfold w y; ring,
      show 2*w p u - 9*y p u/16 = 119*p/80-1+u/120 by unfold w y; ring]
  have hp : transform p m u +
      (if u = 0 then 2*w p u/8 else 4*w p u/(3*8) + (7*gap p u/3)/8) =
      3/8 - p/10 - u/60 := by
    unfold transform h n gap w
    split
    · subst u; ring
    · ring
  rw [hp, add_assoc]

theorem sample10 {p m u : ℝ} (he : u ≤ edge p) :
    sample 10 p m u 0 + loss10 p u = ten p u := by
  rw [sample_zero he]
  unfold loss10 ten
  congr 1
  unfold transform h n gap w
  split
  · subst u; ring
  · ring

theorem transform_le {p m u : ℝ} (lo : 9/14 ≤ p) (he : u ≤ edge p) :
    transform p m u ≤ θ := by
  unfold edge at he
  unfold transform h n θ
  linarith

end GaussCircle
