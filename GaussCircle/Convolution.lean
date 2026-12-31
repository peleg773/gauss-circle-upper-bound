module

public import GaussCircle.Sieve
public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The passage from the level estimate to an average over a family of
equal-volume boxes (Lemma 6). We use the positive majorant obtained by
replacing every point weight by one, retaining multiplicities. -/
@[expose] public noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace GaussCircle.Sieve

variable {α ι : Type*} [MeasurableSpace α] [Fintype ι]
  {μ : Measure α} [IsFiniteMeasure μ] {E : ι → Set α} {v : ℝ}

/-- Cauchy–Schwarz against the constant function, also for a null set. -/
theorem setIntegral_sq_le {f : α → ℝ} (hf : Integrable f μ)
    (hf₂ : Integrable (fun x => f x ^ 2) μ) (s : Set α) :
    (∫ x in s, f x ∂μ) ^ 2 ≤ μ.real s * ∫ x in s, f x ^ 2 ∂μ := by
  have h : ∀ t : ℝ, 0 ≤ μ.real s * (t*t) + (2 * ∫ x in s, f x ∂μ) * t +
      ∫ x in s, f x ^ 2 ∂μ := by
    intro t
    have hpos : 0 ≤ ∫ x in s, t*t + (2*t)*f x + f x ^ 2 ∂μ :=
      integral_nonneg fun x => by simp only [Pi.zero_apply]; nlinarith [sq_nonneg (t + f x)]
    have hi : Integrable (fun x => t*t + (2*t)*f x) (μ.restrict s) :=
      (integrable_const _).add (hf.restrict.const_mul _)
    rw [integral_add hi hf₂.restrict,
      integral_add (integrable_const _) (hf.restrict.const_mul _),
      setIntegral_const, smul_eq_mul, integral_const_mul] at hpos
    linarith
  have hdis := discrim_le_zero h
  unfold discrim at hdis
  linarith

open scoped Classical in
/-- Number of ordered pairs of indices satisfying the spacing condition. -/
def pairCount (P : ι → ι → Prop) : ℕ :=
  ∑ i, (Finset.univ.filter (P i)).card

theorem pairCount_pos [Nonempty ι] {P : ι → ι → Prop} (hP : ∀ i, P i i) :
    0 < (pairCount P : ℝ) := by
  classical
  unfold pairCount
  apply Nat.cast_pos.mpr
  exact Finset.sum_pos (fun i _ => Finset.card_pos.mpr
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP i⟩⟩) Finset.univ_nonempty

/-- Sum of the normalized box indicators. -/
def density (E : ι → Set α) (v : ℝ) (x : α) : ℝ :=
  ∑ i, (E i).indicator (fun _ => v⁻¹) x

omit [MeasurableSpace α] in
theorem density_nonneg (E : ι → Set α) (hv : 0 < v) (x : α) :
    0 ≤ density E v x := by
  exact Finset.sum_nonneg fun i _ => indicator_nonneg (fun _ _ => inv_nonneg.mpr hv.le) _

theorem density_measurable (hE : ∀ i, MeasurableSet (E i)) (v : ℝ) :
    Measurable (density E v) := by
  unfold density
  exact Finset.measurable_fun_sum _ fun i _ => measurable_const.indicator (hE i)

theorem density_integrable (hE : ∀ i, MeasurableSet (E i)) (v : ℝ) :
    Integrable (density E v) μ :=
  integrable_finsetSum _ fun i _ => (integrable_const _).indicator (hE i)

omit [IsFiniteMeasure μ] in
theorem density_mul_integrable (hE : ∀ i, MeasurableSet (E i)) (v : ℝ)
    {f : α → ℝ} (hf : Integrable f μ) :
    Integrable (fun x => density E v x * f x) μ := by
  simp only [density, Finset.sum_mul, ← Set.indicator_mul_left]
  exact integrable_finsetSum _ fun i _ => (hf.const_mul _).indicator (hE i)

omit [IsFiniteMeasure μ] in
theorem integral_density_mul (hE : ∀ i, MeasurableSet (E i)) (v : ℝ)
    {f : α → ℝ} (hf : Integrable f μ) :
    ∫ x, density E v x * f x ∂μ = ∑ i, v⁻¹ * ∫ x in E i, f x ∂μ := by
  simp only [density, Finset.sum_mul, ← Set.indicator_mul_left]
  rw [integral_finsetSum _ (fun i _ => (hf.const_mul _).indicator (hE i))]
  exact Finset.sum_congr rfl fun i _ => by rw [integral_indicator (hE i), integral_const_mul]

theorem density_mass (hE : ∀ i, MeasurableSet (E i)) (hv : 0 < v)
    (hV : ∀ i, μ.real (E i) = v) :
    ∫ x, density E v x ∂μ = (Fintype.card ι : ℝ) := by
  unfold density
  rw [integral_finsetSum _ (fun i _ => (integrable_const _).indicator (hE i))]
  simp [integral_indicator, hE, hV, smul_eq_mul, hv.ne']

/-- Each pair with nonempty intersection contributes at most the reciprocal
volume of one box to the squared norm. -/
theorem density_sq (hE : ∀ i, MeasurableSet (E i)) (hv : 0 < v)
    (hV : ∀ i, μ.real (E i) = v) {P : ι → ι → Prop}
    (hP : ∀ i j, (E i ∩ E j).Nonempty → P i j) :
    ∫ x, density E v x ^ 2 ∂μ ≤ (pairCount P : ℝ) / v := by
  classical
  simp only [sq, integral_density_mul hE v (density_integrable hE v (μ := μ)),
    pairCount, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_le_sum fun i _ => ?_
  have hi : ∫ x in E i, density E v x ∂μ ≤
      ((Finset.univ.filter (P i)).card : ℝ) := by
    unfold density
    rw [integral_finsetSum _ (fun j _ => (integrable_const _).indicator (hE j))]
    calc
      _ ≤ ∑ j, if P i j then (1 : ℝ) else 0 := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [integral_indicator (hE j), setIntegral_const, smul_eq_mul,
          measureReal_restrict_apply (hE j), inter_comm (E j)]
        split
        · exact (mul_le_mul_of_nonneg_right (measureReal_mono inter_subset_left)
            (inv_nonneg.mpr hv.le)).trans_eq (by rw [hV, mul_inv_cancel₀ hv.ne'])
        · rename_i hn
          have he : E i ∩ E j = ∅ := Set.not_nonempty_iff_eq_empty.mp (mt (hP i j) hn)
          simp [he]
      _ = _ := by rw [← Finset.sum_filter]; simp
  rw [div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left hi (inv_nonneg.mpr hv.le)

/-- The three level-set terms in (36). -/
def levelTerms (J D Δ t : ℝ) : ℝ :=
  J^15 / (Δ*t^30) + Δ^(-(1/6 : ℝ))*J^7 / (D*t^22) + J^21 / t^42

/-- Reduce any level estimate to a squared bound against the smoothed
density. The remaining integration depends on the powers in the estimate. -/
theorem average_transfer (hE : ∀ i, MeasurableSet (E i)) (hv : 0 < v)
    (hV : ∀ i, μ.real (E i) = v) {P : ι → ι → Prop}
    (hP : ∀ i j, (E i ∩ E j).Nonempty → P i j)
    {f : α → ℝ} (hf : Integrable f μ) (hm : Measurable f) (hn : ∀ x, 0 ≤ f x)
    {A : ℝ → ℝ} {X : ℝ}
    (levels : ∀ t : ℝ, 0 < t → μ.real {x | t < f x} ≤ v * A t)
    (bound : ∀ ν : Measure α, Integrable f ν → (0 ≤ᵐ[ν] f) →
      (∀ t : ℝ, 0 < t → ν.real {x | t < f x} ≤ (Fintype.card ι : ℝ)) →
      (∀ t : ℝ, 0 < t → (ν.real {x | t < f x})^2 ≤ A t * pairCount P) →
      ∫ x, f x ∂ν ≤ X) :
    ∑ i, v⁻¹ * ∫ x in E i, f x ∂μ ≤ X := by
  let g := density E v
  let w := fun x => ENNReal.ofReal (g x)
  let ν := μ.withDensity w
  have hw : Measurable w := (density_measurable hE v).ennreal_ofReal
  have ht : ∀ᵐ x ∂μ, w x < ∞ := Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hg : ∀ x, 0 ≤ g x := density_nonneg _ hv
  have hwg (x) : (w x).toReal = g x := ENNReal.toReal_ofReal (hg x)
  have gi : Integrable g μ := density_integrable hE v
  have gi₂ : Integrable (fun x => g x ^ 2) μ := by
    simp only [sq]
    exact density_mul_integrable hE v gi
  have νs (s : Set α) (hs : MeasurableSet s) : ν.real s = ∫ x in s, g x ∂μ := by
    rw [measureReal_def, withDensity_apply w hs,
      integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hg)
        gi.restrict.aestronglyMeasurable]
  have fi : Integrable f ν := by
    rw [integrable_withDensity_iff_integrable_smul' hw ht]
    simp only [hwg, smul_eq_mul]
    exact density_mul_integrable hE v hf
  have ef : (∫ x, f x ∂ν) = ∑ i, v⁻¹ * ∫ x in E i, f x ∂μ := by
    rw [integral_withDensity_eq_integral_toReal_smul hw ht]
    simp only [hwg, smul_eq_mul]
    exact integral_density_mul hE v hf
  rw [← ef]
  apply bound ν fi (Filter.Eventually.of_forall hn)
  · intro t _
    rw [νs _ (measurableSet_lt measurable_const hm)]
    exact (setIntegral_le_integral gi (Filter.Eventually.of_forall hg)).trans_eq
      (density_mass hE hv hV)
  · intro t htp
    rw [νs _ (measurableSet_lt measurable_const hm)]
    refine (setIntegral_sq_le gi gi₂ _).trans ?_
    have hp := measureReal_nonneg.trans (levels t htp)
    refine (mul_le_mul (levels t htp)
      ((setIntegral_le_integral gi₂ (Filter.Eventually.of_forall fun _ => sq_nonneg _)).trans
        (density_sq hE hv hV hP)) (integral_nonneg fun _ => sq_nonneg _) hp).trans_eq ?_
    field_simp

/-- Average (36) against a sum of uniform probability densities. The
factor `v * J^15` in the level hypothesis converts box volume to the
ambient scale `J^(-6)`; the constant `K` includes fixed volume factors. -/
theorem average_of_levels [Nonempty ι] (hE : ∀ i, MeasurableSet (E i)) (hv : 0 < v)
    (hV : ∀ i, μ.real (E i) = v) {P : ι → ι → Prop}
    (hP : ∀ i j, (E i ∩ E j).Nonempty → P i j) (hr : ∀ i, P i i)
    {f : α → ℝ} (hf : Integrable f μ) (hm : Measurable f) (hn : ∀ x, 0 ≤ f x)
    {J D Δ K : ℝ} (hJ : 0 < J) (hD : 0 < D) (hΔ : 0 < Δ) (hK : 0 < K)
    (levels : ∀ t : ℝ, 0 < t → μ.real {x | t < f x} ≤
        v * (K * J^15 * D * Δ) * levelTerms J D Δ t) :
    let L : ℝ := Fintype.card ι
    let B : ℝ := pairCount P
    ∑ i, v⁻¹ * ∫ x in E i, f x ∂μ ≤ 2*J*L *
      (root 15 (K*D*B) L + root 11 (K*Δ^(5/6 : ℝ)*B) L +
        root 21 (K*D*Δ*B/J^6) L) := by
  apply average_transfer (A := fun t => K * J^15 * D * Δ * levelTerms J D Δ t)
    hE hv hV hP hf hm hn (fun t ht => by rw [← mul_assoc]; exact levels t ht)
  intro ν fi hn' mass sq
  apply integrated fi hn' hJ (Nat.cast_pos.mpr Fintype.card_pos) hD hΔ
    (pairCount_pos hr) hK mass
  intro t ht
  exact (sq t ht).trans_eq (by unfold levelTerms; ring)

end GaussCircle.Sieve
