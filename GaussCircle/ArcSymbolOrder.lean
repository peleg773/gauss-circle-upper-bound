module

public import GaussCircle.ArcSymbolRange
public import GaussCircle.ArcMonotone

/-! The sign of ω fixes a single order in which the cubic root is
monotone. Both orientations can be used for Abel summation. -/
@[expose] public noncomputable section
namespace GaussCircle.Arc.Third.Scales
open Real Finset Horizontal Coordinate
variable {K L C t R u ω v : ℝ} {p q : Site} (g : Scales K L C t R u ω)
include g

theorem dp (h : p ∈ dualSites K L C full u v) : 0 < offset v p :=
  ((mem_dualSites g.kp g.lp g.cp g.up).mp h).1

theorem xp (h : p ∈ dualSites K L C full u v) : 0 < xCoord v u p :=
  (div_pos g.kp g.cp).trans_le (g.range h).2.1.1

theorem radial_pos (h : p ∈ dualSites K L C full u v) : 0 < (p.2:ℝ) :=
  (div_pos g.lp g.cp).trans_le (g.range h).1.1

theorem ordered (hp : p ∈ dualSites K L C full u v) (_hq : q ∈ dualSites K L C full u v)
    (h : angle p ≤ angle q) : offset v p ≤ offset v q ∧ xCoord v u q ≤ xCoord v u p := by
  have dp := g.dp hp
  have up := g.up
  have he : offset v p ≤ offset v q := sub_le_sub h (le_refl v)
  exact ⟨he,div_le_div_of_nonneg_left up.le (by positivity) (pow_le_pow_left₀ dp.le he 2)⟩

theorem z_order (v : ℝ) :
    ∃ f : Site → ℝ, Coordinate f ∧
      ∀ p ∈ dualSites K L C full u v, ∀ q ∈ dualSites K L C full u v,
        f p ≤ f q → zCoord v u ω p ≤ zCoord v u ω q := by
  have up := g.up
  rcases le_total 0 ω with w|w
  · refine ⟨_,angle_coord.neg,fun p hp q hq h => ?_⟩
    have a := (g.ordered hq hp (neg_le_neg_iff.mp h)).1
    exact rootZ_anti (g.range hq).2.2.2.1 (g.range hp).2.2.2.1
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (g.dp hq).le a _) w) up.le)
  · refine ⟨_,angle_coord,fun p hp q hq h => ?_⟩
    have a := (g.ordered hp hq h).1
    exact rootZ_anti (g.range hq).2.2.2.1 (g.range hp).2.2.2.1
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonpos_left
        (pow_le_pow_left₀ (g.dp hp).le a _) w) up.le)

theorem z_bounds (h : p ∈ dualSites K L C full u v) :
    7/8 ≤ zCoord v u ω p ∧ zCoord v u ω p ≤ 9/8 := (g.range h).2.2.2.2

theorem shape_bound (h : p ∈ dualSites K L C full u v) :
    1/2 ≤ 1 - shapeS u (offset v p) ω := by
  have hl := (g.z_bounds h).1
  change 1/2 ≤ 1-2*(1-zCoord v u ω p)/zCoord v u ω p
  rw [le_sub_comm,div_le_iff₀ (show 0 < zCoord v u ω p by linarith)]
  linarith only [hl]

end GaussCircle.Arc.Third.Scales
