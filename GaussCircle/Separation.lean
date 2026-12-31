module

public import GaussCircle.SeparationWhitney
public import GaussCircle.SeparationProducts
public import GaussCircle.DiscreteSieve

/-! The level estimate (36) of Lemma 6 from the localized outer
estimate (37) with Whitney pair counts and the estimates (39), (41).
The pair counts imply (38). This includes summing the scales, restoring k = J and
treating levels at most two. -/
@[expose] public noncomputable section
open MeasureTheory Set
namespace GaussCircle.Sieve.Separation

variable {D Δ K t : ℝ}

/-- Data on the right of (37), for one set of coefficients and one
level. The indices need only have the counts used in the proof.
The scale and block families may vary with the coefficients or level. -/
structure Family (J : ℕ) (b : Fin J → ℂ) (D Δ K : ℝ) where
  μ : Measure Point
  finite : IsFiniteMeasure μ
  mass : μ.real univ ≤ K
  n : ℕ
  count : (n : ℝ) ≤ K
  s : Fin n → ℝ
  m : Fin n → ℕ
  assignment : (i : Fin n) → Fin (m i) → Assignment J Δ K (s i)
  pos : ∀ i, 0 < s i
  unit : ∀ i, s i ≤ 1
  packing : ∀ i, (m i : ℝ) * s i ≤ K
  estimates : ∀ i j, (assignment i j).Estimates μ D b

variable {J : ℕ} {b : Fin J → ℂ}

def Family.g (a : Family J b D Δ K) (i : Fin a.n) (j : Fin (a.m i)) :=
  squareFunction b (a.assignment i j).caps

def Family.total (a : Family J b D Δ K) (t : ℝ) :=
  ∑ i, ∑ j, upperMoment a.μ (a.g i j) (t^2 * a.s i ^ 2 / K)

/-- Summing the scale contributions, with no further analytic input. -/
theorem Family.total_le (a : Family J b D Δ K) (hb : ∀ k, ‖b k‖ ≤ 1) (h : Parameters J D Δ K)
    (ht : 0 < t) : a.total t ≤ 22*K^56 * costs J D Δ t := by
  let := a.finite
  have hJ := h.Jpos
  have hD := h.Dpos
  have hΔ := h.Δpos
  have hK : 0 < K := lt_of_lt_of_le zero_lt_one h.loss
  have hp : 0 ≤ costs J D Δ t := by unfold costs widthA; positivity
  have hs (i : Fin a.n) :
      (∑ j, upperMoment a.μ (a.g i j) (t^2 * a.s i ^ 2 / K)) ≤ 22*K^55 * costs J D Δ t := by
    refine (Finset.sum_le_sum (s := Finset.univ) fun j _ =>
      ((a.assignment i j).block hb (a.estimates i j)).contribution h
        (a.pos i) (a.unit i) ht a.mass).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc
      _ = (a.m i * a.s i) * (22*K^54 * costs J D Δ t) := by ring
      _ ≤ K * (22*K^54 * costs J D Δ t) :=
        mul_le_mul_of_nonneg_right (a.packing i) (by positivity)
      _ = _ := by ring
  refine (Finset.sum_le_sum (s := Finset.univ) fun i _ => hs i).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right a.count (by positivity : 0 ≤ 22*K^55 * costs J D Δ t)).trans_eq ?_
  ring

/-- Probability on the very same centered box as in LevelEstimate. -/
def probability (J : ℕ) (D Δ : ℝ) (b : Fin J → ℂ) (t : ℝ) :=
  volume.real ({y | t < ‖weyl J b y‖} ∩ window J D Δ (1/2)) /
    volume.real (window J D Δ (1/2))

/-- External analytic and combinatorial inputs. Only the coefficient
families with the final term deleted, and only levels greater than one,
are needed in (37). Family.estimates requires either (39) or the
short-scale estimate (41) on each actual sum of ordered pairs Gᵣ. -/
def OuterEstimate (J : ℕ) (D Δ K : ℝ) : Prop :=
  ∀ b : Fin J → ℂ, (∀ k, ‖b k‖ ≤ 1) → (∀ k, k.val + 1 = J → b k = 0) →
    ∀ t : ℝ, 1 < t → ∃ a : Family J b D Δ K,
      t^22 * probability J D Δ b t ≤ K * a.total t

theorem OuterEstimate.truncated (h : Parameters J D Δ K) (ho : OuterEstimate J D Δ K)
    {b : Fin J → ℂ} (hb : ∀ k, ‖b k‖ ≤ 1) (hend : ∀ k, k.val + 1 = J → b k = 0)
    (ht : 1 < t) :
    probability J D Δ b t ≤ 22*K^57 * levelTerms J D Δ t := by
  have ht' : 0 < t := zero_lt_one.trans ht
  obtain ⟨a, ha⟩ := ho b hb hend t ht
  apply le_of_mul_le_mul_left _ (by positivity : 0 < t^22)
  refine ha.trans ((mul_le_mul_of_nonneg_left (a.total_le hb h ht')
    (zero_le_one.trans h.loss)).trans_eq ?_)
  rw [costs_eq _ _ _ ht']
  ring

private theorem probability_le_one (hJ : 0 < J) (hD : 0 < D) (hΔ : 0 < Δ)
    (b : Fin J → ℂ) (t : ℝ) : probability J D Δ b t ≤ 1 := by
  have hw : 0 < volume.real (window J D Δ (1/2)) := by
    rw [volume_window hJ hD hΔ]
    positivity
  apply (div_le_iff₀ hw).mpr
  rw [one_mul]
  exact measureReal_mono inter_subset_right isCompact_Icc.measure_ne_top

/-- The omitted term has modulus at most one. -/
theorem remove_endpoint (hJ : 0 < J) {b : Fin J → ℂ} (hb : ∀ k, ‖b k‖ ≤ 1)
    (ht : 2 < t) (D Δ : ℝ) :
    ∃ c : Fin J → ℂ, (∀ k, ‖c k‖ ≤ 1) ∧ (∀ k, k.val + 1 = J → c k = 0) ∧
      probability J D Δ b t ≤ probability J D Δ c (t/2) := by
  let l : Fin J := ⟨J-1, by omega⟩
  let c : Fin J → ℂ := fun k => if k = l then 0 else b k
  refine ⟨c, fun k => ?_, fun k hk => ?_, ?_⟩
  · unfold c
    split
    · simp
    · exact hb k
  · have he : k = l := Fin.ext (by dsimp [l]; omega)
    simp [c, he]
  unfold probability
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine measureReal_mono ?_ (measure_ne_top_of_subset inter_subset_right
    isCompact_Icc.measure_ne_top)
  rintro y ⟨hy, hw⟩
  refine ⟨?_, hw⟩
  change t < ‖weyl J b y‖ at hy
  change t/2 < ‖weyl J c y‖
  have he : weyl J b y = weyl J c y + b l * wave (l.val+1) y := by
    unfold weyl
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ l),
      ← Finset.sum_erase_add _ (fun k => c k * wave (k.val+1) y) (Finset.mem_univ l)]
    rw [show c l = 0 by simp [c], zero_mul, add_zero]
    congr 1
    exact Finset.sum_congr rfl fun k hk => by simp [c, (Finset.mem_erase.mp hk).1]
  rw [he] at hy
  have hx := hy.trans_le (norm_add_le _ _)
  rw [norm_mul, norm_wave, mul_one] at hx
  linarith [hb l]

private theorem level_half (J D Δ : ℝ) (hJ : 0 < J) (hD : 0 < D) (hΔ : 0 < Δ)
    (ht : 0 < t) : levelTerms J D Δ (t/2) ≤ 2^42 * levelTerms J D Δ t := by
  have scale (X Y : ℝ) (hx : 0 ≤ X) (hy : 0 < Y) (p : ℕ) (hp : p ≤ 42) :
      X / (Y*(t/2)^p) ≤ 2^42 * (X/(Y*t^p)) := by
    calc
      _ = 2^p * (X/(Y*t^p)) := by rw [div_pow]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hp)
        (by positivity)
  unfold levelTerms
  rw [mul_add, mul_add]
  refine add_le_add (add_le_add (scale _ _ (by positivity) hΔ _ (by decide))
    (scale _ _ (by positivity) hD _ (by decide))) ?_
  simpa using scale (J^21) 1 (by positivity) (by norm_num) 42 le_rfl

/-- The total loss in (36), including the restoration of the endpoint. -/
def levelLoss (K : ℝ) := 22*K^57*2^42

/-- From the estimates on the pieces of the outer square function to
the level input of GaussCircle.Sieve.discrete_of_level. -/
theorem level_of_separation (hJ : 0 < J) (h : Parameters J D Δ K)
    (ho : OuterEstimate J D Δ K) : LevelEstimate J D Δ (levelLoss K) := by
  intro b hb t ht
  have hj := h.Jpos
  have hd := h.Dpos
  have hδ := h.Δpos
  have hk := h.loss
  have hk' : 0 < K := zero_lt_one.trans_le hk
  change probability J D Δ b t ≤ _
  rcases le_or_gt t 2 with hl | hl
  · refine (probability_le_one hJ hd hδ b t).trans ?_
    have hj' : (1 : ℝ) ≤ J := by exact_mod_cast hJ
    have hx : (1:ℝ) ≤ 2^42 * ((J:ℝ)^21 / t^42) := by
      rw [← mul_div_assoc, le_div_iff₀ (by positivity), one_mul]
      exact (pow_le_pow_left₀ ht.le hl 42).trans
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hj'))
    unfold levelLoss levelTerms
    rw [mul_assoc (22*K^57)]
    refine hx.trans (le_trans ?_ (le_mul_of_one_le_left (by positivity)
      (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hk))))
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity)
  · obtain ⟨c, hc, he, hp⟩ := remove_endpoint hJ hb hl D Δ
    refine hp.trans ((ho.truncated h hc he (by linarith : 1 < t/2)).trans ?_)
    unfold levelLoss
    rw [mul_assoc (22*K^57)]
    exact mul_le_mul_of_nonneg_left (level_half _ _ _ hj hd hδ ht) (by positivity)

/-- Choosing the input power ε/57 leaves precisely J^ε in (36).
The constants may depend on ε, as in the draft. -/
theorem level_of_separation_eps (hJ : 0 < J) {ε : ℝ}
    (h : Parameters J D Δ (K*(J:ℝ)^(ε/57)))
    (ho : OuterEstimate J D Δ (K*(J:ℝ)^(ε/57))) :
    LevelEstimate J D Δ (levelLoss K * (J:ℝ)^ε) := by
  have he : levelLoss (K*(J:ℝ)^(ε/57)) = levelLoss K * (J:ℝ)^ε := by
    unfold levelLoss
    rw [mul_pow, ← Real.rpow_mul_natCast (Nat.cast_nonneg J),
      show ε/57 * (↑(57:ℕ):ℝ) = ε by push_cast; ring]
    ring
  rw [← he]
  exact level_of_separation hJ h ho

end GaussCircle.Sieve.Separation
