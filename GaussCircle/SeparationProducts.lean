module

public import GaussCircle.SeparationMoment

/-! The intermediate moment transfers in §6. Both estimates for a
localized product allow an infinite ambient measure. -/
@[expose] public noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace GaussCircle.Sieve

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ} {a b u : ℝ}

/-- The low part of (40), including equality at height u. -/
theorem TwoTails.low_sixteen (hl : TwoTails μ f a b) (hf : Measurable f) (hn : 0 ≤ f)
    (hfin : ∀ t : ℝ, 0 < t → μ {x | t < f x} ≠ ∞)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : 0 < u) :
    IntegrableOn (fun x => f x ^ 16) {x | f x ≤ u} μ ∧
      (∫ x in {x | f x ≤ u}, f x ^ 16 ∂μ) ≤ 16 * (a*u + b*u^6) := by
  let ν := μ.restrict {x | f x ≤ u}
  let g := (Ioc 0 u).indicator (fun _ => a + b*u^5)
  have ig : IntegrableOn g (Ioi 0) := by
    apply Integrable.integrableOn
    exact (integrable_indicator_iff measurableSet_Ioc).mpr (integrableOn_const (by simp))
  have hν (t : ℝ) (ht : 0 < t) : ν {x | t < f x} ≠ ∞ :=
    ne_top_of_le_ne_top (hfin t ht) (Measure.restrict_le_self _)
  have h (t : ℝ) (ht : 0 < t) : ν.real {x | t < f x} * t^15 ≤ g t := by
    unfold g
    by_cases htu : t ≤ u
    · rw [indicator_of_mem (show t ∈ Ioc 0 u from ⟨ht, htu⟩)]
      have hm : ν.real {x | t < f x} ≤ μ.real {x | t < f x} :=
        ENNReal.toReal_mono (hfin t ht) (Measure.restrict_le_self _)
      calc
        _ ≤ (a/t^15 + b/t^10) * t^15 :=
          mul_le_mul_of_nonneg_right (hm.trans (hl t ht)) (by positivity)
        _ = a + b*t^5 := by field_simp
        _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le htu _) hb) _
    · have he : {x | t < f x} ∩ {x | f x ≤ u} = ∅ :=
        eq_empty_iff_forall_notMem.mpr fun _ hx => htu (hx.1.le.trans hx.2)
      rw [measureReal_restrict_apply (measurableSet_lt measurable_const hf), he, measureReal_empty,
        zero_mul]
      exact indicator_nonneg (fun _ _ => by positivity) _
  obtain ⟨hi, hi'⟩ := moment_of_tail_majorant 15 hf hn hν ig h
  refine ⟨hi, hi'.trans_eq ?_⟩
  unfold g
  rw [integral_indicator measurableSet_Ioc,
    Measure.restrict_restrict_of_subset Ioc_subset_Ioi_self, setIntegral_const,
    Real.volume_real_Ioc_of_le hu.le, sub_zero, smul_eq_mul]
  push_cast
  ring

/-- The high part of (40). Capping both tails accounts for the mass
at the bottom of the layer integral without assuming μ is finite. -/
theorem TwoTails.high_nine (hl : TwoTails μ f a b) (hf : Measurable f) (hn : 0 ≤ f)
    (hfin : ∀ t : ℝ, 0 < t → μ {x | t < f x} ≠ ∞)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : 0 < u) :
    IntegrableOn (fun x => f x ^ 9) {x | u < f x} μ ∧
      (∫ x in {x | u < f x}, f x ^ 9 ∂μ) ≤ 18 * (a/u^6 + b/u) := by
  let ν := μ.restrict {x | u < f x}
  let g (t : ℝ) := a / u^7 * capped u 7 t
  let k (t : ℝ) := b / u^2 * capped u 2 t
  obtain ⟨i₁, b₁⟩ := capped_integral hu (by norm_num : (2:ℝ) ≤ 7)
  obtain ⟨i₂, b₂⟩ := capped_integral hu (by norm_num : (2:ℝ) ≤ 2)
  have ig : IntegrableOn g (Ioi 0) := i₁.const_mul _
  have ik : IntegrableOn k (Ioi 0) := i₂.const_mul _
  have hν (t : ℝ) (ht : 0 < t) : ν {x | t < f x} ≠ ∞ :=
    ne_top_of_le_ne_top (hfin t ht) (Measure.restrict_le_self _)
  have h (t : ℝ) (ht : 0 < t) : ν.real {x | t < f x} * t^8 ≤ g t + k t := by
    rw [show ν.real {x | t < f x} = μ.real {x | max t u < f x} by
      rw [measureReal_restrict_apply (measurableSet_lt measurable_const hf)]
      simp only [ofPred_and, max_lt_iff]]
    have hp : 0 < max t u := ht.trans_le (le_max_left ..)
    refine (mul_le_mul (hl _ hp) (pow_le_pow_left₀ ht.le (le_max_left t u) 8)
      (by positivity) (by positivity)).trans_eq ?_
    unfold g k capped tail
    split
    · rename_i htu
      rw [max_eq_right htu]
      field_simp
    · rename_i htu
      rw [max_eq_left (le_of_not_ge htu), Real.rpow_neg ht.le, Real.rpow_neg ht.le,
        Real.rpow_ofNat, Real.rpow_ofNat, Real.rpow_ofNat, Real.rpow_ofNat]
      field_simp
  obtain ⟨hi, hi'⟩ := moment_of_tail_majorant 8 hf hn hν (ig.add ik) h
  refine ⟨hi, hi'.trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add ig ik]
  unfold g k
  rw [integral_const_mul, integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left b₁ (by positivity : 0 ≤ a / u^7))
    (mul_le_mul_of_nonneg_left b₂ (by positivity : 0 ≤ b / u^2))) (by positivity)).trans_eq ?_
  push_cast
  field_simp
  ring

namespace Separation

variable {β ι : Type*} [MeasurableSpace β] {ν : Measure β}
  [Fintype ι] [Nonempty ι] {P : ι → β → ℝ} {N K : ℝ}

/-- Analytic input after splitting at u, projecting and applying
square-sum decoupling. The left sides are on the original probability
box and the right sides are averages over the localized products.
K includes the cost of removing the common cutoff on the box. -/
def SplitBound (μ : Measure α) (ν : Measure β) (f : α → ℝ)
    (P : ι → β → ℝ) (N K : ℝ) : Prop :=
  ∀ u : ℝ, 0 < u → ∃ L H : α → ℝ, 0 ≤ L ∧ 0 ≤ H ∧ (∀ x, f x ≤ L x + H x) ∧
    Integrable (fun x => L x ^ 16) μ ∧ Integrable (fun x => H x ^ 9) μ ∧
    (∫ x, L x ^ 16 ∂μ) ≤ K * (Real.sqrt N)^16 *
      ((∑ i, ∫ y in {y | P i y ≤ u}, P i y ^ 16 ∂ν) / Fintype.card ι) ∧
    (∫ x, H x ^ 9 ∂μ) ≤ K * (Real.sqrt N)^9 *
      ((∑ i, ∫ y in {y | u < P i y}, P i y ^ 9 ∂ν) / Fintype.card ι)

private theorem average_le {M : ℝ} {v : ι → ℝ} (hv : ∀ i, v i ≤ M) :
    (∑ i, v i) / Fintype.card ι ≤ M := by
  apply (div_le_iff₀ (by positivity)).mpr
  refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hv i)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

/-- From the degree-five order-30 and order-20 tails for each
factor to (40). Testing at √z also gives the finiteness required by
the layer integrals when the localized estimates are on all space. -/
theorem twoTails_of_factors {g : α → ℝ} (hf : 0 ≤ f) (hg : 0 ≤ g)
    (hf' : ∀ t : ℝ, 0 < t → μ {x | t < f x} ≠ ∞ ∧
      μ.real {x | t < f x} ≤ a / t^30 + b / t^20)
    (hg' : ∀ t : ℝ, 0 < t → μ {x | t < g x} ≠ ∞ ∧
      μ.real {x | t < g x} ≤ a / t^30 + b / t^20) :
    (∀ z : ℝ, 0 < z → μ {x | z < f x * g x} ≠ ∞) ∧
      TwoTails μ (fun x => f x * g x) (2*a) (2*b) := by
  have h (z : ℝ) (hz : 0 < z) : μ {x | z < f x * g x} ≠ ∞ ∧
      μ.real {x | z < f x * g x} ≤ 2*a / z^15 + 2*b / z^10 := by
    have hs : {x | z < f x * g x} ⊆ {x | √z < f x} ∪ {x | √z < g x} := by
      intro x hx
      by_contra! h
      have h' : f x ≤ √z ∧ g x ≤ √z := by
        simpa only [mem_union, mem_ofPred_eq, not_or, not_lt] using h
      exact (not_le_of_gt hx) ((mul_le_mul h'.1 h'.2 (hg x)
        (le_trans (hf x) h'.1)).trans_eq (Real.mul_self_sqrt hz.le))
    obtain ⟨i₁, h₁⟩ := hf' _ (Real.sqrt_pos.mpr hz)
    obtain ⟨i₂, h₂⟩ := hg' _ (Real.sqrt_pos.mpr hz)
    have hi := measure_union_ne_top i₁ i₂
    refine ⟨measure_ne_top_of_subset hs hi,
      (measureReal_mono hs hi).trans ((measureReal_union_le _ _).trans
        ((add_le_add h₁ h₂).trans_eq ?_))⟩
    rw [show (√z)^30 = ((√z)^2)^15 by ring, show (√z)^20 = ((√z)^2)^10 by ring,
      Real.sq_sqrt hz.le]
    ring
  exact ⟨fun z hz => (h z hz).1, fun z hz => (h z hz).2⟩

/-- The short-scale product input of (41). An order-20 bound B and
a pointwise bound M on both factors yield B M² by AM–GM. In the draft
B is of order (Jr)¹⁰ and M of order Jr. -/
theorem short_product {g : α → ℝ} {M B : ℝ}
    (hf : 0 ≤ f) (hg : 0 ≤ g) (hf' : ∀ x, f x ≤ M) (hg' : ∀ x, g x ≤ M)
    (if' : Integrable (fun x => f x ^ 20) μ) (ig' : Integrable (fun x => g x ^ 20) μ)
    (bf : (∫ x, f x ^ 20 ∂μ) ≤ B) (bg : (∫ x, g x ^ 20 ∂μ) ≤ B) :
    (∫ x, (f x * g x)^11 ∂μ) ≤ B*M^2 := by
  have h (x : α) : (f x * g x)^11 ≤ M^2/2 * (f x^20 + g x^20) := by
    have h₁ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hf x) (hf' x) 2)
      (show 0 ≤ f x^20 by positivity)
    have h₂ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hg x) (hg' x) 2)
      (show 0 ≤ g x^20 by positivity)
    nlinarith only [h₁, h₂, sq_nonneg (f x^11 - g x^11)]
  refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun x =>
    pow_nonneg (mul_nonneg (hf x) (hg x)) 11)
      ((if'.add ig').const_mul (M^2/2)) (Filter.Eventually.of_forall h)).trans ?_
  simp only [Pi.add_apply]
  rw [integral_const_mul, integral_add if' ig']
  refine (mul_le_mul_of_nonneg_left (add_le_add bf bg) (by positivity : 0 ≤ M^2/2)).trans_eq ?_
  ring

private theorem markov [IsFiniteMeasure μ] {z B : ℝ} (hz : 0 < z)
    {p : ℕ} {L : α → ℝ} (hn : 0 ≤ L) (hi : Integrable (fun x => L x ^ p) μ)
    (hb : (∫ x, L x ^ p ∂μ) ≤ B) :
    μ.real {x | z < L x} ≤ B / z^p := by
  apply (le_div_iff₀ (by positivity)).mpr
  rw [mul_comm]
  refine le_trans ?_ ((mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun x => pow_nonneg (hn x) p) hi (z^p)).trans hb)
  exact mul_le_mul_of_nonneg_left (measureReal_mono
    (fun _ hx => pow_le_pow_left₀ hz.le (le_of_lt hx) _)) (by positivity)

/-- (40) plus the two projected square-sum estimates imply (39).
The two factors 2^p in the constant come from testing at half height. -/
theorem twoTails_of_split [IsFiniteMeasure μ]
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hN : 0 < N) (hK : 0 ≤ K)
    (hp : ∀ i, Measurable (P i)) (hn : ∀ i, 0 ≤ P i)
    (hfin : ∀ i, ∀ t : ℝ, 0 < t → ν {x | t < P i x} ≠ ∞)
    (htail : ∀ i, TwoTails ν (P i) a b) (hsplit : SplitBound μ ν f P N K) :
    let C := (16*2^16 + 18*2^9) * K
    TwoTails μ f (C*a*N^(15/2 : ℝ)) (C*b*N^5) := by
  intro C z hz
  let w := Real.sqrt N
  let u := z/w
  have hw : 0 < w := Real.sqrt_pos.mpr hN
  have hu : 0 < u := div_pos hz hw
  obtain ⟨L,H,hL,hH,hf,iL,iH,bL,bH⟩ := hsplit u hu
  have h₁ : μ.real {x | z/2 < L x} ≤
      (K*w^16 * (16 * (a*u + b*u^6))) / (z/2)^16 :=
    markov (by positivity) hL iL (bL.trans (mul_le_mul_of_nonneg_left
      (average_le fun i => ((htail i).low_sixteen (hp i) (hn i) (hfin i) ha hb hu).2)
      (by positivity)))
  have h₂ : μ.real {x | z/2 < H x} ≤
      (K*w^9 * (18 * (a/u^6 + b/u))) / (z/2)^9 :=
    markov (by positivity) hH iH (bH.trans (mul_le_mul_of_nonneg_left
      (average_le fun i => ((htail i).high_nine (hp i) (hn i) (hfin i) ha hb hu).2)
      (by positivity)))
  have hsub : {x | z < f x} ⊆ {x | z/2 < L x} ∪ {x | z/2 < H x} := by
    intro x hx
    change z/2 < L x ∨ z/2 < H x
    change z < f x at hx
    by_cases h : z/2 < L x
    · exact .inl h
    · exact .inr (by linarith [hf x])
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
    ((add_le_add h₁ h₂).trans_eq ?_))
  have he : N^(15/2 : ℝ) = w^15 := by
    rw [Real.rpow_div_two_eq_sqrt _ hN.le, Real.rpow_ofNat]
  have he' : N^5 = w^10 := by
    rw [show w^10 = (w^2)^5 by ring, Real.sq_sqrt hN.le]
  rw [he, he']
  unfold u C
  field_simp

end Separation
end GaussCircle.Sieve
