module

public import GaussCircle.WhitneyRectangles

/-! Enlarging the loss in (37) also lowers every threshold. -/
@[expose] public noncomputable section
namespace GaussCircle.Sieve.Separation.Whitney
open MeasureTheory Finset

variable {J : ℕ} {K L Δ t : ℝ} {μ : Measure Point} {b : Fin J → ℂ}

theorem square_pos (b : Fin J → ℂ) (Δ : ℝ) (d j : ℕ) (x : Point) :
    0 ≤ square b Δ d j x := by
  unfold square squareFunction
  exact sum_nonneg fun _ _ => sq_nonneg _

theorem square_integrable [IsFiniteMeasure μ] (b : Fin J → ℂ) (Δ : ℝ) (d j : ℕ) :
    Integrable (fun x => square b Δ d j x ^ 11) μ := by
  let S := pieces J (level J Δ) d j
  let C := ∑ θ ∈ S, (∑ k ∈ θ, ‖b k‖)^2
  have bound (x : Point) : square b Δ d j x ≤ C := by
    unfold square squareFunction C S
    apply sum_le_sum
    intro θ _
    apply pow_le_pow_left₀ (norm_nonneg _)
    refine (norm_sum_le _ _).trans ?_
    simp only [norm_mul,norm_wave,mul_one,le_refl]
  have hc : Continuous (square b Δ d j) := by
    unfold square squareFunction
    exact continuous_finsetSum _ fun θ _ =>
      (continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_wave (k.val+1))).norm.pow 2
  exact (integrable_const (C^11)).mono_nonneg (hc.pow 11).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => pow_nonneg (square_pos b Δ d j x) _)
    (Filter.Eventually.of_forall fun x => pow_le_pow_left₀ (square_pos b Δ d j x) (bound x) _)

theorem total_mono [IsFiniteMeasure μ] (lp : 0 < L) (le : L ≤ K) :
    L * total μ b Δ L t ≤ K * total μ b Δ K t := by
  have nn : 0 ≤ total μ b Δ L t := by
    refine sum_nonneg fun d _ => sum_nonneg fun j _ => integral_nonneg fun x => ?_
    exact pow_nonneg (square_pos ..) _
  apply mul_le_mul le _ nn (lp.le.trans le)
  refine sum_le_sum fun d _ => sum_le_sum fun j _ => ?_
  exact setIntegral_mono_set (square_integrable b Δ d.val j.val).integrableOn
    (Filter.Eventually.of_forall fun x => pow_nonneg (square_pos ..) _)
    (Filter.Eventually.of_forall fun _ hx =>
      lt_of_le_of_lt (div_le_div_of_nonneg_left (by positivity) lp le) hx)

end GaussCircle.Sieve.Separation.Whitney
