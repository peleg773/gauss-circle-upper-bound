module

public import GaussCircle.ArcPatchIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.MeasureTheory.Function.Jacobian

/-! Physical coordinates for a positive patch. The radial derivative and
the dilation of the horizontal frequency cancel in the Jacobian. -/
set_option maxHeartbeats 1400000
@[expose] public noncomputable section
namespace GaussCircle.Arc.Horizontal.Patch
open MeasureTheory Set Real

variable (P : Patch)

def chart (z : Domain) : Point :=
  let u := z.1.1 * P.δ / P.L
  ![P.phaseOffset z.1, z.2.2, 2 * √u, z.2.1 * √u]

def region (D : ℝ) : Set Domain := P.Q ×ˢ (Icc (-D) D ×ˢ Period)

theorem chart_compact (D : ℝ) : IsCompact (P.chart '' (P.region D)) := by
  apply IsCompact.image (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  apply continuous_pi
  intro i
  fin_cases i <;> simp [chart, phaseOffset] <;> fun_prop

private theorem chart_injOn (D : ℝ) (lp : 0 < P.L) (dp : 0 < P.δ)
    (up : ∀ y ∈ P.Q, 0 < y.1) : InjOn P.chart (P.region D) := by
  intro z hz w hw h
  have uz : 0 < z.1.1 * P.δ / P.L := div_pos (mul_pos (up _ hz.1) dp) lp
  have uw : 0 < w.1.1 * P.δ / P.L := div_pos (mul_pos (up _ hw.1) dp) lp
  have hv : P.offset + P.δ * z.1.2 = P.offset + P.δ * w.1.2 := congrFun h 0
  have hu : 2 * √(z.1.1 * P.δ / P.L) = 2 * √(w.1.1 * P.δ / P.L) := congrFun h 2
  have ho : z.2.1 * √(z.1.1 * P.δ / P.L) = w.2.1 * √(w.1.1 * P.δ / P.L) := congrFun h 3
  have he := mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0) hu
  rw [he] at ho
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ (congrFun h 1))
  · exact mul_right_cancel₀ dp.ne' ((div_left_inj' lp.ne').mp ((sqrt_inj uz.le uw.le).mp he))
  · exact mul_left_cancel₀ dp.ne' (add_left_cancel hv)
  · exact mul_right_cancel₀ (sqrt_pos.2 uw).ne' ho

/-- Write the input in the order (V, α, U, ω) for a triangular derivative. -/
private def coords : Point ≃ᵐ Domain :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) 2).trans <|
    (MeasurableEquiv.prodCongr (.refl ℝ)
      ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans <|
        MeasurableEquiv.prodCongr (.refl ℝ)
          (MeasurableEquiv.finTwoArrow.trans MeasurableEquiv.prodComm))).trans
      MeasurableEquiv.prodAssoc.symm

private theorem coords_apply (x : Point) : coords x = ((x 2, x 0), x 3, x 1) := rfl

private theorem coords_preserving : MeasurePreserving coords := by
  refine (volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) 2).trans ?_
  refine MeasurePreserving.trans ?_ (volume_preserving_prodAssoc.symm _)
  refine (MeasurePreserving.id _).prod ?_
  refine (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans ?_
  exact (MeasurePreserving.id _).prod
    (Measure.measurePreserving_swap.comp (volume_preserving_finTwoArrow ℝ))

private def chartDeriv (x : Point) : Point →L[ℝ] Point :=
  let p : Fin 4 → Point →L[ℝ] ℝ := fun i => ContinuousLinearMap.proj i
  let r := √(x 2 * (P.δ / P.L))
  let dr := (1 / (2 * r)) • ((P.δ / P.L) • p 2)
  ContinuousLinearMap.pi ![P.δ • p 0, p 1, (2 : ℝ) • dr, x 3 • dr + r • p 3]

private theorem chart_hasFDerivAt (x : Point) (hu : 0 < x 2 * (P.δ / P.L)) :
    HasFDerivAt (P.chart ∘ coords) (P.chartDeriv x) x := by
  have hp (i : Fin 4) := hasFDerivAt_apply (𝕜 := ℝ) i x
  have hr := ((hp 2).mul_const (P.δ / P.L)).sqrt hu.ne'
  apply hasFDerivAt_pi''
  intro i
  simp only [Function.comp_apply, coords_apply, chart, phaseOffset, mul_div_assoc]
  fin_cases i
  · exact ((hp 0).const_mul P.δ).const_add P.offset
  · exact hp 1
  · exact hr.const_mul 2
  · exact (hp 3).mul hr

private theorem chart_det (x : Point) (lp : 0 < P.L) (hu : 0 < x 2 * (P.δ / P.L)) :
    |(P.chartDeriv x).det| = P.δ ^ 2 / P.L := by
  suffices h : (P.chartDeriv x).det = P.δ ^ 2 / P.L by
    rw [h, abs_of_nonneg (by positivity)]
  change LinearMap.det (P.chartDeriv x).toLinearMap = _
  rw [← LinearMap.det_toMatrix', Matrix.det_of_isLowerTriangular]
  · rw [Fin.prod_univ_four]
    simp [chartDeriv]
    rw [← mul_div_assoc, mul_comm (x 2)] at hu
    have hr := sqrt_pos.2 hu
    field_simp
  · intro i j hij
    change i < j at hij
    fin_cases i <;> fin_cases j <;>
      first | exact absurd hij (by decide) | simp [chartDeriv]

theorem chart_integral (D : ℝ) (lp : 0 < P.L) (dp : 0 < P.δ)
    (up : ∀ y ∈ P.Q, 0 < y.1) (f : Point → ℝ) :
    (∫ x in P.chart '' (P.region D), f x) =
      (P.δ ^ 2 / P.L) * ∫ z in P.region D, f (P.chart z) := by
  let s := coords ⁻¹' P.region D
  have ms : MeasurableSet s :=
    coords.measurable (measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc))
  have pos (x : Point) (hx : x ∈ s) : 0 < x 2 * (P.δ / P.L) :=
    mul_pos (up _ hx.1) (div_pos dp lp)
  have inj : InjOn (P.chart ∘ coords) s :=
    (P.chart_injOn D lp dp up).comp coords.injective.injOn (fun _ hx => hx)
  have im : (P.chart ∘ coords) '' s = P.chart '' P.region D := by
    rw [image_comp, coords.image_preimage]
  rw [← im, integral_image_eq_integral_abs_det_fderiv_smul volume ms
    (fun x hx => (P.chart_hasFDerivAt x (pos x hx)).hasFDerivWithinAt) inj f,
    ← coords_preserving.setIntegral_preimage_emb coords.measurableEmbedding
      (fun z => f (P.chart z)) (P.region D), ← integral_const_mul]
  apply setIntegral_congr_fun ms
  intro x hx
  simp only [P.chart_det x lp (pos x hx), smul_eq_mul, Function.comp_apply]

end GaussCircle.Arc.Horizontal.Patch
