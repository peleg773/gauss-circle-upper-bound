module

public import GaussCircle.ArcRowJet
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds

/-! Outside the slope interval the nearest endpoint controls the first
derivative. Within unit distance of it we use the curvature instead. -/
@[expose] public noncomputable section
namespace GaussCircle.Arc.Third.Data
open Real Dual.Pair.High

variable {ℓ u v ω a b : ℝ} (g : Data ℓ u v ω a b)
include g

private theorem bend_le {k : ℝ} (hk : k ∈ Set.Icc a b) :
    bend ℓ u ω k ≤ -(size ℓ u a/(128*a)) :=
  g.bend_bound hk.1 (hk.2.trans (by linarith only [g.ba, g.pos]))

private theorem bend_nonpos {k : ℝ} (hk : k ∈ Set.Icc a b) : bend ℓ u ω k ≤ 0 :=
  (g.bend_le hk).trans (neg_nonpos.mpr (div_nonneg g.sp.le (mul_nonneg (by norm_num) g.pos.le)))

theorem anti : AntitoneOn (slope ℓ u v ω) (Set.Icc a b) := by
  exact antitoneOn_of_hasDerivWithinAt_nonpos (f' := bend ℓ u ω) (convex_Icc ..)
    (fun _ hk => (g.slope_jet hk.1).1.continuousAt.continuousWithinAt)
    (fun _ hk => (g.slope_jet (interior_subset hk).1).1.hasDerivWithinAt)
    (fun _ hk => g.bend_nonpos (interior_subset hk))

theorem outer (α q : ℝ) (out : ¬ (slope ℓ u v ω b ≤ q ∧ q ≤ slope ℓ u v ω a)) :
    ‖∫ k in a..b, e (thirdPhase ℓ α u (-v) ω k - q*k)‖ ≤ 256 *
      (endpoint (width ℓ u a) (slope ℓ u v ω a - q) + endpoint (width ℓ u a) (slope ℓ u v ω b - q)) := by
  let F := fun k => 2*π*(thirdPhase ℓ α u (-v) ω k - q*k)
  let D := fun k => 2*π*(slope ℓ u v ω k - q)
  let B := fun k => 2*π*bend ℓ u ω k
  have hF (k : ℝ) (hk : k ∈ Set.Icc a b) : HasDerivAt F (D k) k := by
    have hq : HasDerivAt (fun t => q*t) q k := by
      simpa only [mul_one] using (hasDerivAt_id' k).const_mul q
    exact ((g.phase_jet α hk.1).sub hq).const_mul _
  have hD (k : ℝ) (hk : k ∈ Set.Icc a b) : HasDerivAt D (B k) k :=
    (((g.slope_jet hk.1).1).sub_const q).const_mul _
  have hB : ContinuousOn B (Set.Icc a b) := fun _ hk =>
    (continuousAt_const.mul (g.slope_jet hk.1).2).continuousWithinAt
  have scaled (x : ℝ) : |x| ≤ |2*π*x| := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2*π)]
    exact le_mul_of_one_le_left (abs_nonneg _) (by linarith only [pi_gt_three])
  have bound {x : ℝ} (gap : ∀ k ∈ Set.Icc a b, |x| ≤ |slope ℓ u v ω k - q|) :
      ‖∫ k in a..b, e (thirdPhase ℓ α u (-v) ω k - q*k)‖ ≤ 256*endpoint (width ℓ u a) x := by
    simp only [VanDerCorput.e_as_exp, mul_comm Complex.I]
    rw [endpoint]
    split
    · have hp := div_pos g.sp (mul_pos (by norm_num : (0:ℝ) < 128) g.pos)
      refine (Dual.Poisson.vanDerCorput_integral_second_deriv g.ab hp hF hD hB
        (fun k hk => ?_)).trans ?_
      · exact ((le_neg.mp (g.bend_le hk)).trans (neg_le_abs _)).trans (scaled _)
      · rw [div_eq_mul_inv, ← sqrt_inv, inv_div, mul_div_assoc, sqrt_mul (by norm_num : (0:ℝ) ≤ 128),
          width]
        have h : √(128:ℝ) ≤ 32 := by norm_num [Real.sqrt_le_iff]
        linarith only [mul_le_mul_of_nonneg_right h (sqrt_nonneg (a/size ℓ u a))]
    · rename_i hx
      have hp := zero_lt_one.trans (not_le.mp hx)
      refine (Dual.Poisson.vanDerCorput_integral_first_deriv g.ab hp hF hD hB
        (Or.inr fun _ hk => mul_nonpos_of_nonneg_of_nonpos (by positivity) (g.bend_nonpos hk))
        (fun k hk => (gap k hk).trans (scaled _))).trans ?_
      rw [← mul_div_assoc, mul_one]
      exact div_le_div_of_nonneg_right (by norm_num) hp.le
  have nn (x : ℝ) : 0 ≤ endpoint (width ℓ u a) x := by
    unfold endpoint
    split
    · exact zero_le_one.trans g.wp
    · positivity
  rw [mul_add]
  rw [not_and_or, not_le, not_le] at out
  rcases out with lo | hi
  · refine le_add_of_nonneg_of_le (mul_nonneg (by norm_num) (nn _)) (bound ?_)
    intro k hk
    rw [abs_of_pos (sub_pos.mpr lo)]
    exact (sub_le_sub (g.anti hk ⟨g.ab, le_rfl⟩ hk.2) (le_refl q)).trans (le_abs_self _)
  · refine le_add_of_le_of_nonneg (bound ?_) (mul_nonneg (by norm_num) (nn _))
    intro k hk
    rw [abs_of_neg (sub_neg.mpr hi)]
    exact (neg_le_neg (sub_le_sub (g.anti ⟨le_rfl, g.ab⟩ hk hk.1) (le_refl q))).trans
      (neg_le_abs _)

end GaussCircle.Arc.Third.Data
