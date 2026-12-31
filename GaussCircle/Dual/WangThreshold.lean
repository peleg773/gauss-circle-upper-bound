module

public import GaussCircle.Dual.WangSlice

/-! Wang (2.2)–(2.3) in degree five. A cap of length s has a square
function g. Split according to whether the lower cutoff in the
eighth moment already exceeds the threshold for the restricted tenth. -/
set_option maxHeartbeats 1000000
@[expose] public noncomputable section
namespace GaussCircle.Dual.Wang
open MeasureTheory Set

variable {μ : Measure Five} {g : Five → ℝ} {s J D L t : ℝ}

def above (g : Five → ℝ) (a : ℝ) := {x | a < g x}

/-- The two localized conclusions needed from [JO, Lemma 12.4].
The measure is normalized by the number of periods in the first
four coordinates. Here R = 4 D J^5 and (R^(-1/5)/s)^5 = 1/(R s^5). -/
structure CapMoments (μ : Measure Five) (g : Five → ℝ) (s J D L : ℝ) : Prop where
  meas : Measurable g
  pos : ∀ x, 0 ≤ g x
  int : Integrable (fun x => g x ^ 10) μ
  full : (∫ x, g x ^ 10 ∂μ) ≤ L * (4*D) * J^10 * s^10
  large : (∫ x in above g (L*J*s), g x ^ 10 ∂μ) ≤ L * J^5 * s^5

theorem CapMoments.truncate (h : CapMoments μ g s J D L)
    {u : ℝ} (hu : 0 < u) :
    (∫ x in above g u, g x^8 ∂μ) ≤ (1/u^2) * ∫ x in above g u, g x^10 ∂μ := by
  rw [← integral_const_mul]
  have he : MeasurableSet (above g u) := measurableSet_lt measurable_const h.meas
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => by positivity)
    ((h.int.integrableOn).const_mul _) ?_
  filter_upwards [ae_restrict_mem he] with x hx
  have hi : u < g x := hx
  rw [one_div, ← div_eq_inv_mul,le_div_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu.le hi.le 2)
    (by positivity : 0 ≤ g x^8)).trans_eq (by ring)

theorem CapMoments.bound (h : CapMoments μ g s J D L)
    (hs : 0 < s) (hj : 0 < J) (hd : 0 < D) (hl : 1 ≤ L) (ht : 0 < t) :
    (∫ x in above g (t^2*s^2/L), g x^8 ∂μ) ≤
      L^13*s*(4*D*J^15/t^14 + J^5/t^4) := by
  have lp := zero_lt_one.trans_le hl
  let u := t^2*s^2/L
  have up : 0 < u := by unfold u; positivity
  apply (h.truncate up).trans
  rw [mul_add]
  rcases le_total (L*J*s) u with high | low
  · apply le_add_of_nonneg_of_le (by positivity)
    have sub : above g u ⊆ above g (L*J*s) := fun _ hx => high.trans_lt hx
    have hi := (setIntegral_mono_set h.int.integrableOn
      (Filter.Eventually.of_forall fun x => pow_nonneg (h.pos x) 10)
      (Filter.Eventually.of_forall sub)).trans h.large
    apply (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ 1/u^2)).trans
    calc
      _ = L^3*s*(J^5/t^4) := by unfold u; field_simp
      _ ≤ _ := by gcongr; norm_num
  · apply le_add_of_le_of_nonneg _ (by positivity)
    have small : s ≤ L^2*J/t^2 := by
      apply (le_div_iff₀ (by positivity)).mpr
      apply (mul_le_mul_iff_of_pos_left hs).mp
      exact le_trans (le_of_eq (by ring))
        (((div_le_iff₀ lp).mp low).trans_eq (by ring))
    have hi := (setIntegral_le_integral (s := above g u) h.int
      (Filter.Eventually.of_forall fun x => pow_nonneg (h.pos x) 10)).trans h.full
    apply (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ 1/u^2)).trans
    calc
      _ = L^3*s*(4*D*J^10/t^4)*s^5 := by unfold u; field_simp
      _ ≤ L^3*s*(4*D*J^10/t^4)*(L^2*J/t^2)^5 := by gcongr
      _ = _ := by field_simp

end GaussCircle.Dual.Wang
