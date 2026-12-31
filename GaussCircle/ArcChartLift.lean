module

public import GaussCircle.ArcPatchIntegral
public import GaussCircle.ArcRowTransform

/-! The physical maximal function of a fixed patch, evaluated using
the inverse coordinates and defined everywhere. -/
set_option maxHeartbeats 1000000
@[expose] public noncomputable section
namespace GaussCircle.Arc.Horizontal.Patch
open Real MeasureTheory CommonPrime

variable (P : Patch)

def vertical (x : Point) : ℝ × ℝ := ((x 2/2)^2 * P.L/P.δ,(x 0-P.offset)/P.δ)

def inversePoint (x : Point) : Domain := (P.vertical x, x 3/(x 2/2), x 1)

def lifted (x : Point) := P.cutValue (P.inversePoint x)^10

theorem inverse_physical (v α u ω : ℝ) (up : 0 < u) :
    P.inversePoint (Third.physical v α u ω) = ((u*P.L/P.δ,(v-P.offset)/P.δ), ω, α) := by
  simp [inversePoint,vertical,Third.physical,Real.sq_sqrt up.le,(Real.sqrt_pos.mpr up).ne']

theorem inverse_eval {v α u ω : ℝ} (lp : 0 < P.L) (dp : 0 < P.δ) (up : 0 < u)
    (x : Point) (h : x = Third.physical v α u ω) :
    P.inversePoint x = (P.vertical x,ω,α) ∧ (P.vertical x).1*P.δ/P.L = u ∧
    P.phaseOffset (P.vertical x) = v := by
  rw [h,P.inverse_physical _ _ _ _ up]
  simp only [vertical,Third.physical,phaseOffset,Matrix.cons_val_zero]
  simp [Real.sq_sqrt up.le,lp.ne',dp.ne']
  rw [mul_div_cancel₀ _ dp.ne',add_sub_cancel]

theorem lifted_nonneg (x : Point) : 0 ≤ P.lifted x := by unfold lifted; positivity

theorem lifted_measurable : Measurable P.lifted := by
  have h : Measurable P.cutValue := by
    unfold cutValue
    apply measurable_maximal
    · unfold phaseOffset; fun_prop
    · unfold phaseOffset; fun_prop
    · fun_prop
    · intro p
      unfold amplitude osc
      fun_prop
  have inv : Measurable P.inversePoint := by
    unfold inversePoint vertical
    fun_prop
  exact (h.comp inv).pow_const _

theorem lifted_integrable {s : Set Point} (hs : IsCompact s) : IntegrableOn P.lifted s := by
  classical
  let R := ∑ p ∈ P.S, ‖P.symbol (P.radialCoord p,P.slopeCoord p)‖
  have bound (z : Domain) : P.cutValue z ≤ R := by
    obtain ⟨K,I,J,e⟩ := cuts_attained P.S (P.phaseOffset z.1) (P.amplitude z.1)
      (z.2.2-z.2.1*P.phaseOffset z.1) z.2.1
    rw [cutValue,e,poly]
    refine (norm_sum_le _ _).trans ?_
    simp only [term,amplitude,norm_mul,osc_norm,mul_one]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      ((Finset.filter_subset ..).trans (Finset.filter_subset ..)) (fun _ _ _ => _root_.norm_nonneg _)
  have hi : IntegrableOn (fun _ : Point => R^10) s := integrableOn_const hs.measure_ne_top
  exact hi.mono_nonneg P.lifted_measurable.aestronglyMeasurable
    (Filter.Eventually.of_forall P.lifted_nonneg)
    (Filter.Eventually.of_forall fun x => pow_le_pow_left₀ (Family.nonneg ..) (bound (P.inversePoint x)) _)

end GaussCircle.Arc.Horizontal.Patch
