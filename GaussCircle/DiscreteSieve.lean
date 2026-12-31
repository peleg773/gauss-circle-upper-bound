module

public import GaussCircle.ConvolutionBox

/-! Lemma 6, discrete estimate (35) conditional on the level estimate (36).
Torus points are represented in the centered fundamental domain. To avoid
cutting any of the smoothing boxes at a period boundary, we cover their
union by sixteen translates of the probability box used in (36). -/
@[expose] public noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace GaussCircle.Sieve

variable {J : ℕ} {D D' Δ K : ℝ}

/-- Admissible representatives of points of T⁴ × [-D,D] × [-D',D']. -/
def Located (D D' : ℝ) (x : Point) : Prop :=
  ∀ i, |x i| ≤ if i.val < 4 then 1/2 else if i.val = 4 then D else D'

def radii (J : ℕ) (D Δ r : ℝ) (i : Fin 6) :=
  if i.val < 4 then r else if i.val = 4 then 2*D else 2*Δ/(J : ℝ)^6

def window (J : ℕ) (D Δ r : ℝ) : Set Point :=
  Icc (-radii J D Δ r) (radii J D Δ r)

theorem mem_window {r : ℝ} {y : Point} :
    y ∈ window J D Δ r ↔ ∀ i, |y i| ≤ radii J D Δ r i := by
  simp only [window, mem_Icc, Pi.le_def, Pi.neg_apply, abs_le, forall_and]

theorem volume_window (hJ : 0 < J) (hD : 0 < D) (hΔ : 0 < Δ) :
    volume.real (window J D Δ (1/2)) = 16 * D * Δ / (J : ℝ)^6 := by
  have h : -radii J D Δ (1/2) ≤ radii J D Δ (1/2) := by
    intro i
    simp only [Pi.neg_apply]
    exact neg_le_self (by unfold radii; split_ifs <;> positivity)
  rw [window, measureReal_def, Real.volume_Icc_pi_toReal h]
  norm_num [Fin.prod_univ_succ, radii]
  ring

/-- The smallness requirement on the fifth smoothing width is explicit.
The sixth width already fits because Δ = 1 + J⁶D'. -/
theorem box_subset_window (hJ : 0 < J) (hD : 1 / (48 * (J : ℝ)^5) ≤ D)
    (hD' : 0 ≤ D') {x : Point} (hx : Located D D' x) :
    box J x ⊆ window J D (1 + (J : ℝ)^6 * D') 1 := by
  intro y hy
  rw [mem_window]
  intro i
  calc
    |y i| ≤ |y i - x i| + |x i| := by simpa using abs_add_le (y i - x i) (x i)
    _ ≤ _ := by
      refine (add_le_add (mem_box.mp hy i) (hx i)).trans ?_
      unfold radii width
      split
      · have h₁ : (1 : ℝ) ≤ J := by exact_mod_cast hJ
        have h₂ := one_le_pow₀ h₁ (n := i.val+1)
        have : 1 / (48 * (J : ℝ)^(i.val+1)) ≤ 1/2 := by
          apply one_div_le_one_div_of_le (by norm_num)
          linarith
        linarith
      · rename_i hi
        split
        · rename_i hi'
          rw [hi']
          change 1 / (48 * (J : ℝ)^5) + D ≤ 2*D
          linarith
        · rename_i hi'
          rw [show i.val = 5 by omega]
          change 1 / (48 * (J : ℝ)^6) + D' ≤ 2*(1+(J : ℝ)^6*D')/(J : ℝ)^6
          field_simp
          nlinarith [mul_nonneg (by positivity : 0 ≤ (J : ℝ)^6) hD']

/-- Equation (36) with Lebesgue measure divided by the volume of the
probability box. It suffices to assume it for the centered intervals. -/
def LevelEstimate (J : ℕ) (D Δ K : ℝ) : Prop :=
  ∀ b : Fin J → ℂ, (∀ k, ‖b k‖ ≤ 1) → ∀ t : ℝ, 0 < t →
    volume.real ({y | t < ‖weyl J b y‖} ∩ window J D Δ (1/2)) /
      volume.real (window J D Δ (1/2)) ≤ K * levelTerms J D Δ t

/-- Translating the variables simply modulates the coefficients. -/
def modulate (J : ℕ) (b : Fin J → ℂ) (z : Point) (k : Fin J) :=
  b k * wave (k.val+1) z

theorem weyl_add (J : ℕ) (b : Fin J → ℂ) (z y : Point) :
    weyl J b (z + y) = weyl J (modulate J b z) y := by
  simp only [weyl, modulate, wave_add, mul_assoc]

private def offset (s : Fin 4 → Bool) (i : Fin 6) : ℝ :=
  if h : i.val < 4 then (if s ⟨i.val, h⟩ then 1/2 else -(1/2)) else 0

private theorem cover {y : Point} (hy : y ∈ window J D Δ 1) :
    ∃ s : Fin 4 → Bool, -offset s + y ∈ window J D Δ (1/2) := by
  let s : Fin 4 → Bool := fun i => decide (0 ≤ y ⟨i.val, by omega⟩)
  refine ⟨s, mem_window.mpr fun i => ?_⟩
  have hi := mem_window.mp hy i
  by_cases h : i.val < 4
  · simp only [radii, h, ↓reduceIte, abs_le] at hi
    simp only [Pi.add_apply, Pi.neg_apply, offset, h, ↓reduceDIte, radii, ↓reduceIte,
      s, decide_eq_true_eq, Fin.eta, abs_le]
    split <;> constructor <;> linarith
  · simpa [offset, radii, h] using hi

/-- A fixed loss from the smoothing-box volume, two enlarged short
intervals, and the sixteen translates of the periodic domain. -/
def smoothingLoss (K : ℝ) : ℝ := 256 * 24^6 * K

theorem extend_level_bound {A : ℝ → ℝ} (hJ : 0 < J) (hD : 0 < D) (hΔ : 0 < Δ)
    (hl : ∀ b : Fin J → ℂ, (∀ k, ‖b k‖ ≤ 1) → ∀ t : ℝ, 0 < t →
      volume.real ({y | t < ‖weyl J b y‖} ∩ window J D Δ (1/2)) /
        volume.real (window J D Δ (1/2)) ≤ K * A t) {b : Fin J → ℂ} (hb : ∀ k, ‖b k‖ ≤ 1)
    (t : ℝ) (ht : 0 < t) :
    (volume.restrict (window J D Δ 1)).real {y | t < ‖weyl J b y‖} ≤
      boxVol J * (smoothingLoss K * (J : ℝ)^15 * D * Δ) * A t := by
  let W := window J D Δ (1/2)
  let patch (s : Fin 4 → Bool) := {y | t < ‖weyl J (modulate J b (offset s)) y‖} ∩ W
  let T (s : Fin 4 → Bool) := (fun y => -offset s + y) ⁻¹' (patch s)
  have hT (s) : volume (T s) = volume (patch s) := measure_preimage_add volume _ _
  have hf (s) : volume (T s) ≠ ∞ := by
    rw [hT]
    exact measure_ne_top_of_subset (show patch s ⊆ W from inter_subset_right)
      isCompact_Icc.measure_ne_top
  have hs : {y | t < ‖weyl J b y‖} ∩ window J D Δ 1 ⊆ ⋃ s ∈ Finset.univ, T s := by
    rintro y ⟨hy, hy'⟩
    obtain ⟨s, hs⟩ := cover hy'
    refine mem_iUnion₂.mpr ⟨s, Finset.mem_univ _, ?_, hs⟩
    change t < ‖weyl J (modulate J b (offset s)) (-offset s + y)‖
    rw [← weyl_add, add_neg_cancel_left]
    exact hy
  have hW : 0 < volume.real W := by
    unfold W
    rw [volume_window hJ hD hΔ]
    positivity
  rw [measureReal_restrict_apply' (show MeasurableSet (window J D Δ 1) from measurableSet_Icc)]
  calc
    _ ≤ ∑ s, volume.real (T s) :=
      (measureReal_mono hs (measure_biUnion_ne_top (Finset.finite_toSet _)
        (fun s _ => hf s))).trans (measureReal_biUnion_finset_le _ _)
    _ ≤ ∑ _ : Fin 4 → Bool, K * A t * volume.real W := by
      refine Finset.sum_le_sum fun s _ => ?_
      rw [measureReal_def, hT]
      apply (div_le_iff₀ hW).mp
      exact hl (modulate J b (offset s)) (fun k => by
        simpa only [modulate, norm_mul, norm_wave, mul_one] using hb k) t ht
    _ = _ := by
      unfold W smoothingLoss boxVol
      rw [volume_window hJ hD hΔ]
      norm_num [Fintype.card_fun]
      field_simp
      ring

theorem extended_level (hJ : 0 < J) (hD : 0 < D) (hΔ : 0 < Δ)
    (hl : LevelEstimate J D Δ K) {b : Fin J → ℂ} (hb : ∀ k, ‖b k‖ ≤ 1)
    (t : ℝ) (ht : 0 < t) :
    (volume.restrict (window J D Δ 1)).real {y | t < ‖weyl J b y‖} ≤
      boxVol J * (smoothingLoss K * (J : ℝ)^15 * D * Δ) * levelTerms J D Δ t := by
  exact extend_level_bound (A := levelTerms J D Δ) hJ hD hΔ hl hb t ht

variable {ι : Type*} [Fintype ι]

/-- Number of ordered close pairs from Lemma 6, counted with multiplicity. -/
def spacingPairs (J : ℕ) (x : ι → Point) : ℕ :=
  pairCount fun i j => near J (x i) (x j)

/-- Equation (35) from (36), with an explicit common loss inside the
three roots. We only need the lower bound on D ensuring that the fifth
smoothing width fits, and no upper bound on Δ. -/
theorem discrete_of_level [Nonempty ι] (hJ : 0 < J)
    (hD : 1 / (48 * (J : ℝ)^5) ≤ D) (hD' : 0 ≤ D') (hK : 0 < K)
    (hl : LevelEstimate J D (1 + (J : ℝ)^6 * D') K)
    (x : ι → Point) (hx : ∀ j, Located D D' (x j))
    {a : ι → ℂ} (ha : ∀ j, ‖a j‖ ≤ 1)
    {b : Fin J → ℂ} (hb : ∀ k, ‖b k‖ ≤ 1) :
    let L : ℝ := Fintype.card ι
    let B : ℝ := spacingPairs J x
    let Δ := 1 + (J : ℝ)^6 * D'
    let C := smoothingLoss K
    ‖∑ j, a j * weyl J b (x j)‖ ≤ 4*J*L *
      (root 15 (C*D*B) L + root 11 (C*Δ^(5/6 : ℝ)*B) L +
        root 21 (C*D*Δ*B/(J : ℝ)^6) L) := by
  let δ := 1 + (J : ℝ)^6 * D'
  let W := window J D δ 1
  let μ := volume.restrict W
  let E (i : ι) := box J (x i)
  let P (i j : ι) := near J (x i) (x j)
  have hd : 0 < D := lt_of_lt_of_le (by positivity) hD
  have hδ : 0 < δ := by unfold δ; positivity
  have he : ∀ i, MeasurableSet (E i) := fun _ => measurableSet_Icc
  have hw : ∀ i, E i ⊆ W := fun i => box_subset_window hJ hD hD' (hx i)
  have hv (i : ι) : μ.real (E i) = boxVol J := by
    rw [measureReal_restrict_apply (he i), Set.inter_eq_left.mpr (hw i)]
    exact volume_box hJ _
  have hp (i j : ι) : (E i ∩ E j).Nonempty → P i j := near_of_overlap hJ
  have hc := (continuous_weyl J (rescale J b)).norm
  have hi : Integrable (fun y => ‖weyl J (rescale J b) y‖) μ :=
    hc.continuousOn.integrableOn_compact isCompact_Icc
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr isCompact_Icc.measure_ne_top
  have havg := average_of_levels he (boxVol_pos hJ) hv hp (fun i => near_refl J (x i))
    hi hc.measurable (fun _ => norm_nonneg _) (Nat.cast_pos.mpr hJ) hd hδ
    (show 0 < smoothingLoss K by unfold smoothingLoss; positivity)
    (extended_level hJ hd hδ hl (norm_rescale hJ hb))
  have heq (i : ι) : μ.restrict (E i) = volume.restrict (E i) :=
    Measure.restrict_restrict_of_subset (hw i)
  simp only [heq] at havg
  refine (smooth_sum hJ x ha b).trans
    ((mul_le_mul_of_nonneg_left havg (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_)
  dsimp only [spacingPairs, P, δ]
  ring

/-- The numerical lower bound on D in Lemma 6 guarantees containment
once J is at least the reciprocal of its implicit constant. -/
theorem width_le_of_lower (hJ : 0 < J) (hΔ : 1 ≤ Δ) {c : ℝ}
    (hc : (J : ℝ)⁻¹ ≤ c) (hd : c * (J : ℝ)^(-(12/5 : ℝ)) * Δ^(4/15 : ℝ) ≤ D) :
    1 / (48 * (J : ℝ)^5) ≤ D := by
  have hj : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have hc' : 0 < c := lt_of_lt_of_le (by positivity) hc
  calc
    _ ≤ (J : ℝ)⁻¹ * (J : ℝ)^(-4 : ℝ) := by
      rw [Real.rpow_neg (by positivity), Real.rpow_ofNat]
      field_simp
      norm_num
    _ ≤ c * (J : ℝ)^(-(12/5 : ℝ)) :=
      mul_le_mul hc (Real.rpow_le_rpow_of_exponent_le hj (by norm_num))
        (by positivity) hc'.le
    _ ≤ c * (J : ℝ)^(-(12/5 : ℝ)) * Δ^(4/15 : ℝ) :=
      le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hΔ (by norm_num))
    _ ≤ D := hd

theorem root_mul_le {C X q : ℝ} (hC : 1 ≤ C) (hX : 0 ≤ X)
    (hq : (2*q)⁻¹ ≤ 1) (L : ℝ) : root q (C*X) L ≤ C * root q X L := by
  unfold root
  rw [mul_div_assoc, Real.mul_rpow (by linarith : 0 ≤ C) (by positivity)]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le hC hq) (by positivity)

/-- The bracket on the right-hand side of (35). -/
def discreteTerms (J D Δ B L : ℝ) :=
  (D*B/L^2)^(1/30 : ℝ) + (Δ^(5/6 : ℝ)*B/L^2)^(1/22 : ℝ) +
    (D*Δ*B/(J^6*L^2))^(1/42 : ℝ)

/-- Lemma 6, (36) implies (35). The loss `K * J^ε` is independent of
the points and of L. The lower bound on D has implicit constant c, and
we take J ≥ 1/c. The analytic proof of (36) is the hypothesis `hl`. -/
theorem lemma6_of_36 (hJ : 0 < J) {ε c : ℝ} (hε : 0 ≤ ε) (hK : 1 ≤ K)
    (hc : (J : ℝ)⁻¹ ≤ c) (hD' : 0 ≤ D')
    (hD : c * (J : ℝ)^(-(12/5 : ℝ)) * (1 + (J : ℝ)^6 * D')^(4/15 : ℝ) ≤ D)
    (hl : LevelEstimate J D (1 + (J : ℝ)^6 * D') (K * (J : ℝ)^ε))
    (x : ι → Point) (hx : ∀ j, Located D D' (x j))
    {a : ι → ℂ} (ha : ∀ j, ‖a j‖ ≤ 1)
    {b : Fin J → ℂ} (hb : ∀ k, ‖b k‖ ≤ 1) :
    let L : ℝ := Fintype.card ι
    let B : ℝ := spacingPairs J x
    let Δ := 1 + (J : ℝ)^6 * D'
    ‖∑ j, a j * weyl J b (x j)‖ ≤ (4*smoothingLoss K) * (J : ℝ)^ε *
      J*L * discreteTerms J D Δ B L := by
  cases isEmpty_or_nonempty ι with
  | inl => simp
  | inr h =>
    let C := smoothingLoss (K * (J : ℝ)^ε)
    let L : ℝ := Fintype.card ι
    let B : ℝ := spacingPairs J x
    let δ := 1 + (J : ℝ)^6 * D'
    have hδ : 1 ≤ δ := le_add_of_nonneg_right (by positivity)
    have hw := width_le_of_lower hJ hδ hc hD
    have hd : 0 < D := lt_of_lt_of_le (by positivity) hw
    have hj : (1 : ℝ) ≤ J := by exact_mod_cast hJ
    have hk : 1 ≤ K * (J : ℝ)^ε := one_le_mul_of_one_le_of_one_le hK
      (Real.one_le_rpow hj hε)
    have hC : 1 ≤ C := by
      unfold C smoothingLoss
      exact one_le_mul_of_one_le_of_one_le (by norm_num) hk
    have hB : 0 ≤ B := Nat.cast_nonneg _
    have hL : 0 ≤ L := Nat.cast_nonneg _
    have hδ' : 0 < δ := by linarith
    have h₁ := root_mul_le (X := D*B) (q := 15) hC (by positivity) (by norm_num) L
    have h₂ := root_mul_le (X := δ^(5/6 : ℝ)*B) (q := 11) hC
      (by positivity) (by norm_num) L
    have h₃ := root_mul_le (X := D*δ*B/(J : ℝ)^6) (q := 21) hC
      (by positivity) (by norm_num) L
    rw [← mul_assoc] at h₁ h₂
    rw [← mul_div_assoc, ← mul_assoc, ← mul_assoc] at h₃
    refine (discrete_of_level hJ hw hD' (by linarith : 0 < K * (J : ℝ)^ε)
      hl x hx ha hb).trans ?_
    refine (mul_le_mul_of_nonneg_left (add_le_add (add_le_add h₁ h₂) h₃)
      (by positivity : 0 ≤ 4 * (J : ℝ) * L)).trans_eq ?_
    dsimp only [C, smoothingLoss, root, discreteTerms, δ, L, B]
    rw [div_div]
    norm_num
    ring

private def vertical (z : ℝ) (i : Fin 6) : ℝ := if i.val = 4 then z else 0

private theorem shift_window {y : Point} (hy : y ∈ window J (2*D) Δ (1/2))
    {z : ℝ} (hz : (0 ≤ y 4 ∧ z = 2*D) ∨ (y 4 ≤ 0 ∧ z = -(2*D))) :
    -vertical z + y ∈ window J D Δ (1/2) := by
  refine mem_window.mpr fun i => ?_
  have hi := mem_window.mp hy i
  by_cases h : i.val = 4
  · have he : i = 4 := Fin.ext h
    subst i
    norm_num [radii, vertical, abs_le] at hi ⊢
    rcases hz with ⟨h₁, rfl⟩ | ⟨h₁, rfl⟩ <;> constructor <;> linarith
  · simpa [vertical, radii, h] using hi

/-- Double the fifth interval by translation. This costs at most a
factor two in the level estimate, since only its middle term depends on D. -/
theorem LevelEstimate.double (hl : LevelEstimate J D Δ K) (hJ : 0 < J)
    (hD : 0 < D) (hΔ : 0 < Δ) (hK : 0 < K) : LevelEstimate J (2*D) Δ (2*K) := by
  intro b hb t ht
  let W := window J D Δ (1/2)
  let A (z : ℝ) := {y | t < ‖weyl J (modulate J b (vertical z)) y‖} ∩ W
  let T (z : ℝ) := (fun y => -vertical z + y) ⁻¹' (A z)
  have hT (z) : volume (T z) = volume (A z) := measure_preimage_add volume _ _
  have hf (z) : volume (T z) ≠ ∞ := by
    rw [hT]
    exact measure_ne_top_of_subset (show A z ⊆ W from inter_subset_right)
      isCompact_Icc.measure_ne_top
  have hW : 0 < volume.real W := by
    unfold W
    rw [volume_window hJ hD hΔ]
    positivity
  have hi (z) : volume.real (T z) ≤ K * levelTerms J D Δ t * volume.real W := by
    rw [measureReal_def, hT]
    apply (div_le_iff₀ hW).mp
    exact hl _ (fun k => by simpa only [modulate, norm_mul, norm_wave, mul_one] using hb k) t ht
  have hs : {y | t < ‖weyl J b y‖} ∩ window J (2*D) Δ (1/2) ⊆ T (2*D) ∪ T (-(2*D)) := by
    rintro y ⟨hy, hy'⟩
    have hmem (z) (hz : -vertical z + y ∈ W) : y ∈ T z := by
      refine ⟨?_, hz⟩
      change t < ‖weyl J (modulate J b (vertical z)) (-vertical z + y)‖
      rw [← weyl_add, add_neg_cancel_left]
      exact hy
    rcases le_total 0 (y 4) with h | h
    · exact Or.inl (hmem _ (shift_window hy' (.inl ⟨h, rfl⟩)))
    · exact Or.inr (hmem _ (shift_window hy' (.inr ⟨h, rfl⟩)))
  have hvol : volume.real (window J (2*D) Δ (1/2)) = 2 * volume.real W := by
    unfold W
    rw [volume_window hJ (by positivity) hΔ, volume_window hJ hD hΔ]
    ring
  have hlev : levelTerms J D Δ t ≤ 2 * levelTerms J (2*D) Δ t := by
    unfold levelTerms
    have hm : Δ^(-(1/6 : ℝ)) * (J : ℝ)^7 / (D*t^22) =
        2 * (Δ^(-(1/6 : ℝ)) * (J : ℝ)^7 / (2*D*t^22)) := by ring
    rw [hm]
    linarith [show 0 ≤ (J : ℝ)^15 / (Δ*t^30) by positivity,
      show 0 ≤ (J : ℝ)^21 / t^42 by positivity]
  rw [hvol]
  apply (div_le_iff₀ (by positivity)).mpr
  refine (measureReal_mono hs (measure_union_ne_top (hf _) (hf _))).trans ?_
  refine (measureReal_union_le _ _).trans ((add_le_add (hi _) (hi _)).trans ?_)
  nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlev hK.le) hW.le]

theorem LevelEstimate.dilate (hl : LevelEstimate J D Δ K) (hJ : 0 < J)
    (hD : 0 < D) (hΔ : 0 < Δ) (hK : 0 < K) (n : ℕ) :
    LevelEstimate J (2^n*D) Δ (2^n*K) := by
  induction n with
  | zero => simpa using hl
  | succ n ih =>
    rw [pow_succ', mul_assoc, mul_assoc]
    exact ih.double hJ (by positivity) hΔ (by positivity)

private theorem discreteTerms_dilate {M B L : ℝ} (hM : 1 ≤ M) (hD : 0 < D)
    (hΔ : 0 < Δ) (hB : 0 ≤ B) :
    discreteTerms J (M*D) Δ B L ≤ M * discreteTerms J D Δ B L := by
  have hpow {X q : ℝ} (hX : 0 ≤ X) (hq : q ≤ 1) : (M*X)^q ≤ M * X^q := by
    rw [Real.mul_rpow (by linarith : 0 ≤ M) hX]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le hM hq) (by positivity)
  unfold discreteTerms
  rw [mul_add, mul_add]
  refine add_le_add (add_le_add ?_ (le_mul_of_one_le_left (by positivity) hM)) ?_
  · rw [mul_assoc M, mul_div_assoc]
    exact hpow (by positivity) (by norm_num)
  · rw [mul_assoc M, mul_assoc M, mul_div_assoc]
    exact hpow (by positivity) (by norm_num)

universe u

/-- Uniform version of (36) ⇒ (35), including every J ≥ 1. For a given
implicit constant c in the lower bound on D we widen the fifth interval
by a fixed dyadic multiple, sufficient for the smoothing width to fit.
The resulting constant is uniform also in the number of points. -/
theorem lemma6_uniform {c : ℝ} (hc : 0 < c) (hK : 1 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ {J : ℕ} {D D' ε : ℝ}, 0 < J → 0 ≤ ε → 0 ≤ D' →
      c * (J : ℝ)^(-(12/5 : ℝ)) * (1 + (J : ℝ)^6 * D')^(4/15 : ℝ) ≤ D →
      LevelEstimate J D (1 + (J : ℝ)^6 * D') (K * (J : ℝ)^ε) →
      ∀ {ι : Type u} [Fintype ι] (x : ι → Point), (∀ j, Located D D' (x j)) →
        ∀ {a : ι → ℂ}, (∀ j, ‖a j‖ ≤ 1) → ∀ {b : Fin J → ℂ}, (∀ k, ‖b k‖ ≤ 1) →
          let L : ℝ := Fintype.card ι
          let B : ℝ := spacingPairs J x
          let Δ := 1 + (J : ℝ)^6 * D'
          ‖∑ j, a j * weyl J b (x j)‖ ≤ C * (J : ℝ)^ε *
            J*L * discreteTerms J D Δ B L := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt c⁻¹ (by norm_num : (1 : ℝ) < 2)
  let M : ℝ := 2^n
  have hM : 1 ≤ M := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hM' : 0 < M := by linarith
  have hK' : 0 < K := by linarith
  refine ⟨4 * smoothingLoss (M*K) * M, by unfold smoothingLoss; positivity, ?_⟩
  intro J D D' ε hJ hε hD' hd hl ι _ x hx a ha b hb
  have hδ : 0 < 1 + (J : ℝ)^6 * D' := by positivity
  have hD : 0 < D := lt_of_lt_of_le (by positivity) hd
  have hwide : LevelEstimate J (M*D) (1 + (J : ℝ)^6 * D') (M*K * (J : ℝ)^ε) := by
    rw [mul_assoc M]
    exact hl.dilate hJ hD hδ (by positivity) n
  have hlower : (M*c) * (J : ℝ)^(-(12/5 : ℝ)) *
      (1 + (J : ℝ)^6 * D')^(4/15 : ℝ) ≤ M*D := by
    rw [mul_assoc M, mul_assoc M]
    exact mul_le_mul_of_nonneg_left hd hM'.le
  have hfit : (J : ℝ)⁻¹ ≤ M*c :=
    (inv_le_one_of_one_le₀ (by exact_mod_cast hJ : (1 : ℝ) ≤ J)).trans
      ((inv_le_iff_one_le_mul₀ hc).mp hn.le)
  have hloc (j) : Located (M*D) D' (x j) := by
    intro i
    refine (hx j i).trans ?_
    split_ifs <;> first | exact le_rfl | exact le_mul_of_one_le_left hD.le hM
  refine (lemma6_of_36 hJ hε (one_le_mul_of_one_le_of_one_le hM hK) hfit hD'
    hlower hwide x hloc ha hb).trans ?_
  refine (mul_le_mul_of_nonneg_left
    (discreteTerms_dilate (J := J) hM hD hδ (Nat.cast_nonneg (spacingPairs J x)))
    (by unfold smoothingLoss; positivity)).trans_eq ?_
  ring

end GaussCircle.Sieve
