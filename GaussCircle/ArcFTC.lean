module

public import GaussCircle.ArcSampling
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Coordinate derivatives and the one-dimensional FTC for Hu §II.3.
Taking a derivative in a previously unused coordinate sets the
corresponding bit in the coefficient mask. -/
@[expose] public noncomputable section
namespace GaussCircle.Arc
open MeasureTheory Finset Function

variable {K L : ℝ} {m : Mask} {i : Fin 4}

theorem scale_pos (hK : 0 < K) (hL : 0 < L) (i : Fin 4) : 0 < scale K L i := by
  fin_cases i <;> simp [scale] <;> positivity

theorem coeff_update (hK : 0 < K) (hL : 0 < L) (hi : m i = 0) (a : ℤ × ℤ) :
    scale K L i * coeff K L (update m i 1) a = coeff K L m a * frequency a i := by
  unfold coeff
  rw [← prod_erase_mul _ _ (mem_univ i), ← prod_erase_mul univ
    (fun j => (frequency a j / scale K L j) ^ (m j).val) (mem_univ i)]
  have h : ∏ j ∈ univ.erase i, (frequency a j / scale K L j) ^ (update m i 1 j).val =
      ∏ j ∈ univ.erase i, (frequency a j / scale K L j) ^ (m j).val := by
    exact prod_congr rfl fun j hj => by rw [update_of_ne (mem_erase.mp hj).1]
  rw [h, hi, update_self]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, mul_one]
  rw [mul_left_comm, mul_div_cancel₀ _ (scale_pos hK hL i).ne']

private theorem phase_deriv (x y : Point) (i : Fin 4) (u : ℝ) :
    HasDerivAt (fun r => ∑ j, update x i r j * y j) (y i) u := by
  have h (r : ℝ) : ∑ j, update x i r j * y j =
      (∑ j ∈ univ.erase i, x j * y j) + r * y i := by
    rw [← sum_erase_add _ _ (mem_univ i), update_self]
    exact congrArg (· + r * y i) (sum_congr rfl fun j hj => by
      rw [update_of_ne (mem_erase.mp hj).1])
  simp_rw [h]
  simpa using ((hasDerivAt_id u).mul_const (y i)).const_add (∑ j ∈ univ.erase i, x j * y j)

def factor (K L : ℝ) (i : Fin 4) : ℂ := 2 * Real.pi * Complex.I * scale K L i

theorem prefix_deriv (hK : 0 < K) (hL : 0 < L) (hi : m i = 0)
    (S : Finset (ℤ × ℤ)) (x : Point) (u : ℝ) :
    HasDerivAt (fun r => prefixSum K L m S (update x i r))
      (factor K L i * prefixSum K L (update m i 1) S (update x i u)) u := by
  unfold prefixSum
  rw [Finset.mul_sum]
  apply HasDerivAt.fun_sum
  intro a _
  have h := (((phase_deriv x (frequency a) i u).ofReal_comp.const_mul
    (2 * Real.pi * Complex.I)).cexp).const_mul (coeff K L m a : ℂ)
  convert h using 1
  · rfl
  have hc := congrArg Complex.ofReal (coeff_update hK hL hi a)
  push_cast at hc
  unfold factor e
  rw [mul_assoc _ (scale K L i : ℂ), ← mul_assoc (scale K L i : ℂ), hc]
  ring

theorem continuous_prefix (K L : ℝ) (m : Mask) (S : Finset (ℤ × ℤ)) :
    Continuous (prefixSum K L m S) := by
  unfold prefixSum e
  fun_prop

theorem prefix_ftc (hK : 0 < K) (hL : 0 < L) (hi : m i = 0)
    (S : Finset (ℤ × ℤ)) (x : Point) (a b : ℝ) :
    prefixSum K L m S (update x i b) - prefixSum K L m S (update x i a) =
      factor K L i * ∫ r in a..b, prefixSum K L (update m i 1) S (update x i r) := by
  rw [← intervalIntegral.integral_const_mul]
  symm
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => prefix_deriv hK hL hi S x u)
  exact (continuous_const.mul ((continuous_prefix K L (update m i 1) S).comp
    (continuous_const.update i continuous_id))).intervalIntegrable _ _

theorem factor_norm (hK : 0 < K) (hL : 0 < L) (i : Fin 4) :
    ‖factor K L i‖ = 2 * Real.pi * scale K L i := by
  simp [factor, abs_of_pos Real.pi_pos, abs_of_pos (scale_pos hK hL i)]

private theorem line_integrable (K L c : ℝ) (m : Mask) (x : Point) (i : Fin 4) (a b : ℝ) :
    IntegrableOn (fun r => peak K L c m (update x i r)) (Set.Icc a b) :=
  ((continuous_peak K L c m).comp
    (continuous_const.update i continuous_id)).continuousOn.integrableOn_compact isCompact_Icc

/-- Uniform variation along a whole side, using the same support for
the value and its derivative. -/
theorem line_variation (hK : 0 < K) (hL : 0 < L) (hi : m i = 0) (c : ℝ)
    (x : Point) {a b r : ℝ} (hx : x i ∈ Set.Icc a b) (hr : r ∈ Set.Icc a b) :
    peak K L c m x ≤ peak K L c m (update x i r) + (2*Real.pi*scale K L i) *
      ∫ u in Set.Icc a b, peak K L c (update m i 1) (update x i u) := by
  obtain ⟨J,hJ⟩ := peak_attained K L c m x
  let S := support K L c J
  let f := fun u => prefixSum K L (update m i 1) S (update x i u)
  have hf : Continuous f := (continuous_prefix K L (update m i 1) S).comp
    (continuous_const.update i continuous_id)
  have hsub : Set.uIoc r (x i) ⊆ Set.Icc a b :=
    Set.uIoc_subset_uIcc.trans (Set.uIcc_subset_Icc hr hx)
  have bound : ‖∫ u in r..x i, f u‖ ≤
      ∫ u in Set.Icc a b, peak K L c (update m i 1) (update x i u) := by
    apply intervalIntegral.norm_integral_le_integral_norm_uIoc.trans
    apply (integral_mono (hf.norm.continuousOn.integrableOn_compact isCompact_Icc |>.mono_set hsub)
      ((line_integrable K L c (update m i 1) x i a b).mono_set hsub)
      (fun u => prefix_le_peak K L c (update m i 1) J (update x i u))).trans
    exact setIntegral_mono_set (line_integrable K L c (update m i 1) x i a b)
      (Filter.Eventually.of_forall fun u => peak_nonneg _ _ _ _ _)
      (Filter.Eventually.of_forall fun _ hu => hsub hu)
  have he := prefix_ftc hK hL hi S x r (x i)
  rw [update_eq_self] at he
  rw [hJ]
  apply (norm_le_norm_sub_add _ (prefixSum K L m S (update x i r))).trans
  rw [he, norm_mul, factor_norm hK hL, add_comm]
  exact add_le_add (prefix_le_peak K L c m J _) (mul_le_mul_of_nonneg_left bound
    (mul_nonneg (by positivity) (scale_pos hK hL i).le))

/-- One coordinate of the product FTC bound. Choosing side lengths
at most 1/(2π Eᵢ) makes the coefficient of each average at most one. -/
theorem line_average (hK : 0 < K) (hL : 0 < L) (hi : m i = 0) (c : ℝ)
    (x : Point) {a b : ℝ} (hx : x i ∈ Set.Icc a b) (hab : a < b)
    (hside : (b-a) * (2*Real.pi*scale K L i) ≤ 1) :
    peak K L c m x ≤
      ((∫ r in Set.Icc a b, peak K L c m (update x i r)) +
       (∫ r in Set.Icc a b, peak K L c (update m i 1) (update x i r))) / (b-a) := by
  let V := ∫ r in Set.Icc a b, peak K L c (update m i 1) (update x i r)
  have hv : 0 ≤ V := integral_nonneg fun _ => peak_nonneg _ _ _ _ _
  let D := (2*Real.pi*scale K L i) * V
  have hf := line_integrable K L c m x i a b
  have hd : IntegrableOn (fun _ => D) (Set.Icc a b) :=
    integrableOn_const isCompact_Icc.measure_ne_top
  have hx' : IntegrableOn (fun _ => peak K L c m x) (Set.Icc a b) :=
    integrableOn_const isCompact_Icc.measure_ne_top
  have h := setIntegral_mono_on hx' (hf.add hd) measurableSet_Icc
    (fun r hr => line_variation hK hL hi c x hx hr)
  simp only [Pi.add_apply, integral_add hf hd, setIntegral_const, smul_eq_mul,
    Real.volume_real_Icc_of_le hab.le] at h
  rw [le_div_iff₀ (sub_pos.mpr hab), mul_comm]
  apply h.trans
  exact add_le_add le_rfl (show (b-a) * D ≤ V by
    unfold D
    rw [← mul_assoc]
    exact mul_le_of_le_one_left hv hside)

end GaussCircle.Arc
