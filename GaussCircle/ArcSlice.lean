module

public import GaussCircle.ArcFTC
public import Mathlib.MeasureTheory.Integral.Pi

/-! Integrate the line-average result along one side of a four-dimensional
cell. The other three coordinates are kept fixed until the last step. -/
set_option maxHeartbeats 1000000
@[expose] public noncomputable section
namespace GaussCircle.Arc
open MeasureTheory Function

set_option backward.isDefEq.respectTransparency false in
theorem slice_mono (a b : Point) (i : Fin 4) {f g : Point → ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (h : ∀ z : Point, (∫ r in Set.Icc (a i) (b i), f (update z i r)) ≤
      ∫ r in Set.Icc (a i) (b i), g (update z i r)) :
    (∫ x in Set.Icc a b, f x) ≤ ∫ x in Set.Icc a b, g x := by
  let μ : Fin 4 → Measure ℝ := fun j => volume.restrict (Set.Icc (a j) (b j))
  let (j : Fin 4) : IsFiniteMeasure (μ j) :=
    isFiniteMeasure_restrict.mpr isCompact_Icc.measure_ne_top
  have he : (volume : Measure Point).restrict (Set.Icc a b) = Measure.pi μ := by
    rw [← Set.pi_univ_Icc]
    exact Measure.restrict_pi_pi (fun _ : Fin 4 => (volume : Measure ℝ)) _
  have hf' : Integrable f (Measure.pi μ) := by
    rw [← he]
    exact hf.continuousOn.integrableOn_compact isCompact_Icc
  have hg' : Integrable g (Measure.pi μ) := by
    rw [← he]
    exact hg.continuousOn.integrableOn_compact isCompact_Icc
  have mp := (measurePreserving_piFinSuccAbove (n := 3) μ i).symm
  have F := mp.integrable_comp_of_integrable hf'
  have G := mp.integrable_comp_of_integrable hg'
  rw [he, ← mp.integral_comp' f, ← mp.integral_comp' g]
  refine (integral_prod_symm _ F).le.trans ((integral_mono F.integral_prod_right
    G.integral_prod_right ?_).trans_eq (integral_prod_symm _ G).symm)
  intro y
  have hs := h (i.insertNth (α := fun _ => ℝ) 0 y)
  simpa only [Function.comp_apply,MeasurableEquiv.piFinSuccAbove_symm_apply,
    Fin.insertNthEquiv,Equiv.coe_fn_mk,Fin.update_insertNth, μ] using hs

end GaussCircle.Arc
