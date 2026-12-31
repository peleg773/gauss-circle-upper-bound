module

public import GaussCircle.ArcRow

/-! Slope bounds and normalized endpoint coordinates for a row of Lemma 7. -/
@[expose] public noncomputable section
namespace GaussCircle.Arc.Third.Data
open Real

variable {ℓ u v ω a b : ℝ} (g : Data ℓ u v ω a b)
include g

private theorem left_scale {k : ℝ} (hk : a ≤ k) (hu : k ≤ 3*a) :
    1/2 ≤ √(a/k) ∧ √(a/k) ≤ 1 := by
  have kp := g.pos.trans_le hk
  constructor
  · apply le_sqrt_of_sq_le
    rw [le_div_iff₀ kp]
    linarith only [hu, g.pos]
  · rw [sqrt_le_left zero_le_one, one_pow]
    exact (div_le_one kp).mpr hk

theorem slope_bounds {k : ℝ} (hk : a ≤ k) (hu : k ≤ 3*a) :
    size ℓ u a / 4 ≤ slope ℓ u v ω k - ℓ*v ∧ slope ℓ u v ω k - ℓ*v ≤ 2*size ℓ u a := by
  have kp := g.pos.trans_le hk
  obtain ⟨hl, hr⟩ := g.left_scale hk hu
  have hω : |ω/(2*k)| ≤ 1/2 := by
    rw [abs_div, abs_of_pos (by positivity : 0 < 2*k), div_le_iff₀ (by positivity)]
    linarith only [g.small, g.pos, hk]
  obtain ⟨hw₁, hw₂⟩ := abs_le.mp hω
  have hlo : 1/2 ≤ 1-ω/(2*k) := by linarith only [hw₂]
  have hhi : 1-ω/(2*k) ≤ 2 := by linarith only [hw₁]
  have he : slope ℓ u v ω k - ℓ*v = size ℓ u a * (√(a/k) * (1-ω/(2*k))) := by
    have ap := g.pos
    rw [slope, size, sqrt_div ap.le, pow_succ (√k) 2, sq_sqrt kp.le]
    field_simp
    ring
  rw [he]
  constructor
  · calc
      _ = size ℓ u a * (1/2 * (1/2)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul hl hlo (by norm_num) (sqrt_nonneg _)) g.sp.le
  · calc
      _ ≤ size ℓ u a * (1 * 2) := mul_le_mul_of_nonneg_left
        (mul_le_mul hr hhi (by linarith only [hlo]) zero_le_one) g.sp.le
      _ = _ := by ring

theorem slope_range {k : ℝ} (hk : a ≤ k) (hu : k ≤ 3*a) :
    0 ≤ slope ℓ u v ω k ∧ slope ℓ u v ω k ≤ extent ℓ u a := by
  obtain ⟨hl, hr⟩ := g.slope_bounds hk hu
  unfold extent
  constructor
  · linarith only [hl, g.lo, g.sp]
  · linarith only [hr, g.hi]

theorem normalized {X : ℝ} (hx : X ∈ Set.Icc a b) :
    1/2 ≤ √(a/X) ∧ √(a/X) ≤ 1 ∧ 1 ≤ √(b/X) ∧ √(b/X) ≤ 2 ∧ X*√(a/X)^2 = a ∧ X*√(b/X)^2 = b := by
  have xp := g.pos.trans_le hx.1
  obtain ⟨hl, hr⟩ := g.left_scale hx.1 (by linarith only [hx.2, g.ba, g.pos])
  refine ⟨hl, hr, ?_, ?_, ?_, ?_⟩
  · apply le_sqrt_of_sq_le
    rw [one_pow]
    exact (one_le_div xp).mpr hx.2
  · rw [sqrt_le_left (by norm_num), div_le_iff₀ xp]
    linarith only [hx.1, g.ba, g.pos]
  · rw [sq_sqrt (div_nonneg g.pos.le xp.le), mul_div_cancel₀ _ xp.ne']
  · rw [sq_sqrt (div_nonneg (xp.le.trans hx.2) xp.le), mul_div_cancel₀ _ xp.ne']

end GaussCircle.Arc.Third.Data
