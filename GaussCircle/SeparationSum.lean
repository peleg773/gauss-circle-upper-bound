module

public import GaussCircle.SeparationScales

/-! Summing the diagonal and the separation scales on the large-value
set in (37). No disjointness of the large-value sets is required. -/
@[expose] public noncomputable section
open MeasureTheory Set
namespace GaussCircle.Sieve.Separation

variable {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
  {J D Δ K r s t : ℝ}

/-- Selecting one large piece costs K¹¹ in the integrand, a factor K
in the threshold, and the sum of at most K integrals. -/
theorem upperMoment_sum [Fintype ι] [Nonempty ι] {T B : ℝ} {g : α → ℝ}
    (hg : Measurable g) (hn : 0 ≤ g) (hK : 0 < K) (hB : 0 ≤ B)
    (hcard : (Fintype.card ι : ℝ) ≤ K) (f : ι → α → ℝ)
    (hf : ∀ i, Measurable (f i)) (hp : ∀ i, 0 ≤ f i)
    (hi : ∀ i, Integrable (fun x => f i x ^ 11) μ)
    (hs : ∀ x, g x ≤ ∑ i, f i x)
    (hb : ∀ i, upperMoment μ (f i) (T/K) ≤ B) :
    upperMoment μ g T ≤ K^12 * B := by
  let p (i : ι) := {x | T/K < f i x}.indicator (fun x => f i x ^ 11)
  have pi (i : ι) : Integrable (p i) μ :=
    (hi i).indicator (measurableSet_lt measurable_const (hf i))
  have pn (x : α) (i : ι) : 0 ≤ p i x :=
    indicator_nonneg (fun y _ => pow_nonneg (hp i y) _) _
  have ps (i : ι) : (∫ x, p i x ∂μ) ≤ B := by
    unfold p
    rw [integral_indicator (measurableSet_lt measurable_const (hf i))]
    exact hb i
  have hle (x : α) :
      {x | T < g x}.indicator (fun x => g x ^ 11) x ≤ K^11 * ∑ i, p i x := by
    by_cases hx : T < g x
    · obtain ⟨i, hi', hmax⟩ := Finset.exists_max_image Finset.univ
        (fun i => f i x) Finset.univ_nonempty
      have hgi : g x ≤ K * f i x := by
        refine (hs x).trans ((Finset.sum_le_sum hmax).trans ?_)
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hcard (hp i x)
      have hlarge : T/K < f i x := (div_lt_iff₀ hK).mpr (by rw [mul_comm]; exact hx.trans_le hgi)
      rw [indicator_of_mem (show x ∈ {x | T < g x} from hx)]
      refine (pow_le_pow_left₀ (hn x) hgi 11).trans ?_
      rw [mul_pow]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine le_trans (le_of_eq ?_) (Finset.single_le_sum (fun j _ => pn x j) hi')
      exact (indicator_of_mem (show x ∈ {x | T/K < f i x} from hlarge) (fun y => f i y ^ 11)).symm
    · rw [indicator_of_notMem (show x ∉ {x | T < g x} from hx)]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun i _ => pn x i))
  unfold upperMoment
  rw [← integral_indicator (measurableSet_lt measurable_const hg)]
  refine (integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun x => indicator_nonneg (fun y _ => pow_nonneg (hn y) _) x)
    ((integrable_finsetSum Finset.univ (fun i _ => pi i)).const_mul (K^11))
    (Filter.Eventually.of_forall hle)).trans ?_
  rw [integral_const_mul, integral_finsetSum _ (fun i _ => pi i)]
  calc
    _ ≤ K^11 * ∑ _ : ι, B := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum (fun i _ => ps i)) (by positivity)
    _ ≤ K^11 * (K * B) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard hB) (by positivity)
    _ = _ := by ring

/-- An absolute value of a single Gᵣ. The alternatives are (39), or
(41) at a separation at most K times r_c. The bound (38) applies to both. -/
structure Piece (μ : Measure α) (J D Δ K s : ℝ) (f : α → ℝ) : Prop where
  measurable : Measurable f
  nonneg : 0 ≤ f
  scale : ∃ r : ℝ, 0 < r ∧ r ≤ s ∧ r ≤ K * widthA Δ ∧ (∀ x, f x ≤ K*J^2*r*s) ∧
    (TwoTails μ f (K*(J*r)^15*(s/r)^(15/2 : ℝ)) (K*(J*r)^5*(s/r)^5/D) ∨
      (J*r ≤ K * D^(-(1/4 : ℝ)) ∧
       (∫ x, f x ^ 11 ∂μ) ≤ K * (s/r)^(11/2 : ℝ) * (J*r)^12))

/-- The pointwise majorization obtained by the Whitney decomposition of
gν. The extra summand accounts for the diagonal, including when n = 0. -/
def Block (μ : Measure α) (J D Δ K s : ℝ) (g : α → ℝ) : Prop :=
  Measurable g ∧ 0 ≤ g ∧ ∃ (n : ℕ) (f : Fin n → α → ℝ), (n:ℝ)+1 ≤ K ∧
    (∀ i, Piece μ J D Δ K s (f i)) ∧ (∀ x, g x ≤ K*J*s + ∑ i, f i x)

variable [IsFiniteMeasure μ]

theorem Piece.integrable {f : α → ℝ} (p : Piece μ J D Δ K s f) :
    Integrable (fun x => f x ^ 11) μ := by
  obtain ⟨r, _, _, _, h, _⟩ := p.scale
  exact (integrable_const ((K*J^2*r*s)^11)).mono_nonneg
    ((p.measurable.pow_const _).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x => pow_nonneg (p.nonneg x) _)
    (Filter.Eventually.of_forall fun x => pow_le_pow_left₀ (p.nonneg x) (h x) _)

/-- The costs before dividing by t²². -/
def costs (J D Δ t : ℝ) := J^15/(Δ*t^8) + widthA Δ*J^7/D + J^21/t^20

theorem costs_eq (J D Δ : ℝ) (ht : 0 < t) :
    costs J D Δ t = t^22 * levelTerms J D Δ t := by
  unfold costs widthA levelTerms
  simp only [mul_add]
  congr 2 <;> field_simp

theorem Piece.contribution (h : Parameters J D Δ K) (hs : 0 < s) (hs' : s ≤ 1)
    (ht : 0 < t) {f : α → ℝ} (p : Piece μ J D Δ K s f) :
    upperMoment μ f (threshold K s t) ≤ 22*K^42*s*costs J D Δ t := by
  have hK := h.loss
  have hJ := h.Jpos
  have hD := h.Dpos
  have hΔ := h.Δpos
  have hp : 0 < K := by linarith
  have hw : 0 < widthA Δ := by unfold widthA; positivity
  obtain ⟨r, hr, hrs, ha, hm, hl | ⟨hc, hi⟩⟩ := p.scale
  · refine (long_contribution h hr hrs hs' ha ht p.measurable p.nonneg hm hl).trans ?_
    unfold costs
    exact mul_le_mul (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hK (by decide : 15 ≤ 42))
        (by norm_num : (0:ℝ) ≤ 22)) hs.le)
      (le_add_of_nonneg_right (by positivity)) (by positivity) (by positivity)
  · refine (setIntegral_le_integral p.integrable
      (Filter.Eventually.of_forall fun x => pow_nonneg (p.nonneg x) _)).trans
      (hi.trans ((short_contribution h hr hs hs' hc).trans ?_))
    have hk : K^9 ≤ 22*K^42 :=
      (pow_le_pow_right₀ hK (by decide : 9 ≤ 42)).trans
        (le_mul_of_one_le_left (by positivity) (by norm_num))
    unfold costs
    exact mul_le_mul (mul_le_mul_of_nonneg_right hk hs.le)
      ((le_add_of_nonneg_left (by positivity)).trans (le_add_of_nonneg_right (by positivity)))
      (by positivity) (by positivity)

/-- Each ν gives a factor s against the scale count in (37). -/
theorem Block.contribution (h : Parameters J D Δ K) (hs : 0 < s) (hs' : s ≤ 1)
    (ht : 0 < t) (hm : μ.real univ ≤ K) {g : α → ℝ} (b : Block μ J D Δ K s g) :
    upperMoment μ g (t^2*s^2/K) ≤ 22*K^54*s*costs J D Δ t := by
  obtain ⟨hg, hn, n, f, hcard, hp, hb⟩ := b
  have hK := h.loss
  have hJ := h.Jpos
  have hD := h.Dpos
  have hΔ := h.Δpos
  have hk : 0 < K := by linarith
  let F : Option (Fin n) → α → ℝ := fun i => i.elim (fun _ => K*J*s) f
  have hsum (x : α) : g x ≤ ∑ i, F i x := by rw [Fintype.sum_option]; exact hb x
  rw [show 22*K^54*s*costs J D Δ t = K^12 * (22*K^42*s*costs J D Δ t) by ring]
  refine upperMoment_sum hg hn hk (by unfold costs widthA; positivity)
    (by simpa using hcard) F ?_ ?_ ?_ hsum ?_
  · rintro (_ | i)
    · exact measurable_const
    · exact (hp i).measurable
  · rintro (_ | i)
    · exact fun _ => mul_nonneg (mul_nonneg hk.le hJ.le) hs.le
    · exact (hp i).nonneg
  · rintro (_ | i)
    · exact integrable_const (μ := μ) ((K*J*s)^11)
    · exact (hp i).integrable
  · rw [div_div, ← sq]
    rintro (_ | i)
    · refine (diagonal_contribution hJ hK hs ht hm).trans ?_
      unfold costs widthA
      exact mul_le_mul (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_left (by positivity) (by norm_num)) hs.le)
        (le_add_of_nonneg_left (by positivity)) (by positivity) (by positivity)
    · exact (hp i).contribution h hs hs' ht

end GaussCircle.Sieve.Separation
