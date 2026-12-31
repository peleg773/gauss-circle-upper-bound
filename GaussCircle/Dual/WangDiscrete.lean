module

public import GaussCircle.Dual.WangLayer
public import GaussCircle.Dual.Wang

/-! [Wa, Lemma 2.2] for d = 5 from [Wa, Proposition 2.1].
The smoothing boxes and density argument are shared with §6 of the draft. -/
set_option maxHeartbeats 1000000
@[expose] public noncomputable section
namespace GaussCircle.Dual.Wang
open MeasureTheory Set Sieve

variable {J : ℕ} {D D' K : ℝ} {ι : Type} [Fintype ι]

theorem discrete_levels [Nonempty ι] (hj : 0 < J)
    (hw : 1 / (48 * (J:ℝ)^5) ≤ D) (hd' : 0 ≤ D') (hk : 0 < K)
    (src : FiveLevels J D K)
    (x : ι → Point) (hx : ∀ j, Located D D' (x j))
    {a : ι → ℂ} (ha : ∀ j, ‖a j‖ ≤ 1)
    {b : Fin J → ℂ} (hb : ∀ k, ‖b k‖ ≤ 1) :
    let L : ℝ := Fintype.card ι
    let B : ℝ := spacingPairs J x
    let Δ := 1 + (J : ℝ)^6 * D'
    let C := smoothingLoss K
    ‖∑ j, a j * weyl J b (x j)‖ ≤ 4*J*L *
      (root 15 (C*(Δ*D*B)) L + root 10 (C*(Δ*B)) L) := by
  let δ := 1 + (J:ℝ)^6 * D'
  let W := window J D δ 1
  let μ := volume.restrict W
  let E (i : ι) := box J (x i)
  let P (i j : ι) := near J (x i) (x j)
  let L : ℝ := Fintype.card ι
  let B : ℝ := pairCount P
  let C := smoothingLoss K
  have hd : 0 < D := lt_of_lt_of_le (by positivity) hw
  have hδ : 0 < δ := by unfold δ; positivity
  have he : ∀ i, MeasurableSet (E i) := fun _ => measurableSet_Icc
  have incl : ∀ i, E i ⊆ W := fun i => box_subset_window hj hw hd' (hx i)
  have hv (i : ι) : μ.real (E i) = boxVol J := by
    rw [measureReal_restrict_apply (he i), Set.inter_eq_left.mpr (incl i)]
    exact volume_box hj _
  have hp (i j : ι) : (E i ∩ E j).Nonempty → P i j := near_of_overlap hj
  have hc := (continuous_weyl J (rescale J b)).norm
  have hi : Integrable (fun y => ‖weyl J (rescale J b) y‖) μ :=
    hc.continuousOn.integrableOn_compact isCompact_Icc
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr isCompact_Icc.measure_ne_top
  have lev := extend_level_bound (A := tails J D) hj hd hδ
    (slice_levels hj hd hδ hk src) (norm_rescale hj hb)
  have hB : 0 < B := pairCount_pos (P := P) fun i => near_refl J (x i)
  have hC : 0 < C := by unfold C smoothingLoss; positivity
  have havg : ∑ i, (boxVol J)⁻¹ * ∫ y in E i, ‖weyl J (rescale J b) y‖ ∂μ ≤
      2*J*L * (root 15 (C*(δ*D*B)) L + root 10 (C*(δ*B)) L) := by
    apply average_transfer (A := fun t => C * (J:ℝ)^15 * D * δ * tails J D t)
      he (boxVol_pos hj) hv hp hi hc.measurable (fun _ => norm_nonneg _)
      (fun t ht => by rw [← mul_assoc]; exact lev t ht)
    intro ν fi hn mass sq
    exact integrate_levels fi hn (Nat.cast_pos.mpr hj)
      (Nat.cast_pos.mpr Fintype.card_pos) hd hδ hB hC mass sq
  have heq (i : ι) : μ.restrict (E i) = volume.restrict (E i) :=
    Measure.restrict_restrict_of_subset (incl i)
  simp only [heq] at havg
  refine (smooth_sum hj x ha b).trans
    ((mul_le_mul_of_nonneg_left havg (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_)
  dsimp only [spacingPairs,P,δ,L,B,C]
  ring

theorem lemma22_of_prop21 (src : Proposition21) : Lemma22 := by
  intro η he
  obtain ⟨K,hk,est⟩ := src η he
  have kp : 0 < K := by linarith
  refine ⟨4*smoothingLoss K, by unfold smoothingLoss; positivity, ?_⟩
  intro J D D' hj hl hu hd' ι _ x hx a ha b hb
  cases isEmpty_or_nonempty ι with
  | inl => simp
  | inr h =>
    have hd : 0 < D := lt_of_lt_of_le (by positivity) hl
    have hJ : 1 ≤ (J:ℝ) := by exact_mod_cast hj
    have hw : 1 / (48 * (J:ℝ)^5) ≤ D := by
      apply le_trans _ hl
      rw [← one_div]
      apply one_div_le_one_div_of_le (by positivity)
      exact (pow_le_pow_right₀ hJ (by decide : 4 ≤ 5)).trans
        (le_mul_of_one_le_left (by positivity) (by norm_num))
    have src' := est J hj D (by linarith) (by linarith)
    let C := smoothingLoss (K * (J:ℝ)^η)
    let L : ℝ := Fintype.card ι
    let B : ℝ := spacingPairs J x
    let δ := 1 + (J:ℝ)^6 * D'
    have hδ : 0 < δ := by unfold δ; positivity
    have hB : 0 ≤ B := Nat.cast_nonneg _
    have hC : 1 ≤ C := one_le_mul_of_one_le_of_one_le (by norm_num : (1:ℝ) ≤ 256*24^6)
      (one_le_mul_of_one_le_of_one_le hk (Real.one_le_rpow hJ he.le))
    have h₁ := root_mul_le (X := δ*D*B) (q := 15) hC (by positivity) (by norm_num) L
    have h₂ := root_mul_le (X := δ*B) (q := 10) hC (by positivity) (by norm_num) L
    apply (discrete_levels hj hw hd' (by positivity) src' x hx ha hb).trans
    refine (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂)
      (by positivity : 0 ≤ 4*(J:ℝ)*L)).trans_eq ?_
    dsimp only [C, smoothingLoss, root, terms, δ, L, B]
    rw [mul_div_assoc,mul_div_assoc]
    norm_num
    ring

end GaussCircle.Dual.Wang
