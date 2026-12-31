module

public import GaussCircle.ArcRow

/-! The first two derivatives of a row in Lemma 7 and a uniform
curvature bound on the enlarged interval from a to 3a. -/
@[expose] public noncomputable section
namespace GaussCircle.Arc.Third.Data
open Real

variable {ℓ u v ω a b : ℝ} (g : Data ℓ u v ω a b)
include g

theorem phase_jet (α : ℝ) {k : ℝ} (hk : a ≤ k) :
    HasDerivAt (thirdPhase ℓ α u (-v) ω) (slope ℓ u v ω k) k := by
  simpa only [slope, sub_neg_eq_add] using
    thirdPhase_derivative ℓ α u (-v) ω (g.pos.trans_le hk)

theorem slope_jet {k : ℝ} (hk : a ≤ k) :
    HasDerivAt (slope ℓ u v ω) (bend ℓ u ω k) k ∧ ContinuousAt (bend ℓ u ω) k := by
  have kp := g.pos.trans_le hk
  have rp := sqrt_pos.mpr kp
  constructor
  · have hs := Real.hasDerivAt_sqrt kp.ne'
    have h₁ := (hasDerivAt_const k (√u)).div hs rp.ne'
    have h₂ := (hasDerivAt_const k (ω*√u)).div ((hs.fun_pow 3).const_mul 2)
      (show 2*(√k)^3 ≠ 0 by positivity)
    convert (((h₁.sub h₂).add_const v).const_mul ℓ) using 1
    · rfl
    rw [bend, show 2*k-3*ω = 2*(√k)^2-3*ω by rw [sq_sqrt kp.le]]
    field_simp
    ring
  · unfold bend
    fun_prop (disch := positivity)

theorem bend_bound {k : ℝ} (hk : a ≤ k) (hu : k ≤ 3*a) :
    bend ℓ u ω k ≤ -(size ℓ u a/(128*a)) := by
  have ap := g.pos
  have kp := ap.trans_le hk
  have lp := g.lp
  have hn : a ≤ 2*k-3*ω := by linarith only [hk, ap, (abs_le.mp g.small).2]
  have hr : √k ≤ 2*√a := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [mul_pow, sq_sqrt ap.le]
    linarith only [hu, ap]
  have hp : (√k)^5 ≤ 32*(√a)^5 := by
    simpa only [mul_pow, show (2:ℝ)^5 = 32 by norm_num] using
      pow_le_pow_left₀ (sqrt_nonneg k) hr 5
  rw [bend, neg_le_neg_iff, size]
  calc
    _ = ℓ*√u*a/(4*(32*(√a)^5)) := by
      rw [show (√a)^5 = ((√a)^2)^2*√a by ring, sq_sqrt ap.le]
      field_simp
      ring
    _ ≤ _ := by
      gcongr
      exact mul_nonneg (mul_nonneg lp.le (sqrt_nonneg _)) (ap.le.trans hn)

end GaussCircle.Arc.Third.Data
