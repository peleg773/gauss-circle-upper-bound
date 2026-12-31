module

public import GaussCircle.ArcChartCost
public import GaussCircle.ArcStaticMajorant

/-! Choose the pointwise tenth root of the sum of patch integrands.
The integral sums over patches before the moment root is taken. -/
set_option maxHeartbeats 1200000
@[expose] public noncomputable section
namespace GaussCircle.Arc.Horizontal
open Real Finset MeasureTheory Third

theorem aggregate {n : ℕ} (hn : 0 < n) (P : Fin n → Patch)
    {K L C t W D A : ℝ} (wp : 0 < W)
    (mass : ∀ j, (n:ℝ)*(∫ x, (P j).price D x) ≤ volume.real (window K t C)*(A*W)^10)
    (cover : ∀ x ∈ window K t C, ∀ u ω : ℝ, 0 < u → x = physical (x 0) (x 1) u ω →
      |ω| ≤ 2*C^2 → ∃ j, plainPeak K L C (x 0) (x 1) u ω ^ 10 ≤ (P j).price D x) :
    StaticMajorant K L t C W A := by
  let F (x : Point) := ∑ j, (P j).price D x
  have fi : Integrable F := integrable_finsetSum _ fun j _ => (P j).price_integrable D
  have fn (x : Point) : 0 ≤ F x := sum_nonneg fun j _ => (P j).price_nonneg D x
  have h : (∫ x, F x) ≤ volume.real (window K t C)*(A*W)^10 := by
    have hp : 0 < (n:ℝ) := by positivity
    apply le_of_mul_le_mul_left _ hp
    unfold F
    rw [integral_finsetSum _ (fun j _ => (P j).price_integrable D),mul_sum]
    apply (sum_le_sum (fun j _ => mass j)).trans_eq
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  let Z (x : Point) := F x ^ ((↑(10:ℕ):ℝ)⁻¹)
  have zp (x : Point) : 0 ≤ Z x := Real.rpow_nonneg (fn x) _
  have e (x : Point) : Z x ^ 10 = F x := rpow_inv_natCast_pow (fn x) (by decide : 10 ≠ 0)
  refine ⟨fun x => Z x/W,fun x _ => div_nonneg (zp x) wp.le,?_,?_,?_⟩
  · simp_rw [div_pow,e]
    exact (fi.div_const _).integrableOn
  · simp_rw [div_pow,e]
    rw [integral_div,div_le_iff₀ (by positivity)]
    rw [mul_pow,← mul_assoc] at h
    exact (setIntegral_le_integral fi (Filter.Eventually.of_forall fn)).trans h
  · intro x hx u ω up eq ho
    obtain ⟨j,hj⟩ := cover x hx u ω up eq ho
    apply div_le_div_of_nonneg_right _ wp.le
    apply (pow_le_pow_iff_left₀ (Family.nonneg ..) (zp x) (by decide : 10 ≠ 0)).mp
    rw [e]
    exact hj.trans (single_le_sum (f:=fun j => (P j).price D x)
      (fun k _ => (P k).price_nonneg D x) (mem_univ j))

end GaussCircle.Arc.Horizontal
