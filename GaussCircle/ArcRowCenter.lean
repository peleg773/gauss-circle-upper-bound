module

public import GaussCircle.ArcRow

/-! Recover the cubic saddle and the quadratic scales from a row slope. -/
public section
namespace GaussCircle.Arc.Third.Data
open Real

variable {ℓ u v ω a b : ℝ} (g : Data ℓ u v ω a b)
include g

theorem center_eq {X q : ℝ} (hx : X ∈ Set.Icc a b) (hq : slope ℓ u v ω X = q) :
    let d := q/ℓ-v
    let z := 1-ω/(2*X)
    let s := 2*(1-z)/z
    0 < d ∧ z ∈ Set.Icc (7/8) (9/8) ∧ z^3-z^2 = -(ω*d^2/u)/2 ∧ X = kStar u d z ∧
      |s| ≤ 1/16 ∧ √u = d*√X*(1+s/2) ∧ ω*√u = s*d*X*√X := by
  intro d z s
  have xp := g.pos.trans_le hx.1
  have up := g.up
  have hroot := sqrt_pos.mpr xp
  have hb : |1-z| ≤ 1/256 := by
    unfold z
    rw [sub_sub_cancel, abs_div, abs_of_pos (by positivity : 0 < 2*X),
      div_le_iff₀ (by positivity)]
    linarith only [g.small, hx.1]
  obtain ⟨hl, hr⟩ := abs_le.mp hb
  have hz : z ∈ Set.Icc (7/8) (9/8) := by constructor <;> linarith only [hl, hr]
  have zp : 0 < z := by linarith only [hz.1]
  have hw : ω = 2*X*(1-z) := by
    unfold z
    rw [sub_sub_cancel, mul_div_cancel₀ _ (by positivity)]
  have hd : d = √u/√X*z := by
    have h := g.slope_gap q X
    rw [hq, sub_self, Quadratic.gap] at h
    have he := sub_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left g.lp.ne')
    unfold d
    rw [← he, pow_succ (√X) 2, sq_sqrt xp.le, hw]
    field_simp
    ring
  have hd2 : d^2 = u/X*z^2 := by
    rw [hd, mul_pow, div_pow, sq_sqrt up.le, sq_sqrt xp.le]
  refine ⟨by rw [hd]; positivity, hz, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hd2, hw]
    field_simp
    ring
  · rw [kStar, kZero, hd2]
    field_simp
  · unfold s
    rw [abs_div, abs_mul, abs_of_pos zp, abs_of_pos (by norm_num : (0:ℝ) < 2),
      div_le_iff₀ zp]
    linarith only [hb, hz.1]
  · unfold s
    rw [hd]
    field_simp
    ring
  · unfold s
    rw [hd, hw]
    field_simp

end GaussCircle.Arc.Third.Data
