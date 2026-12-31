module

public import GaussCircle.DiscreteSieve

/-! [Wa, Proposition 2.1] on the central interval of length 4D.
The sixth variable is integrated out after modulating the coefficients. -/
set_option maxHeartbeats 1000000
@[expose] public noncomputable section
namespace GaussCircle.Dual.Wang
open MeasureTheory Set Sieve
open scoped ENNReal

abbrev Five := Fin 5 → ℝ

def weyl5 (J : ℕ) (b : Fin J → ℂ) (x : Five) : ℂ :=
  ∑ k, b k * e (∑ i, x i * ((k.val+1 : ℕ):ℝ)^(i.val+1))

def side (D : ℝ) (i : Fin 5) : ℝ := if i.val < 4 then 1/2 else 2*D

def fiveBox (D : ℝ) : Set Five := Icc (-side D) (side D)

/-- Unnormalized volume. The first term in (2.1) has a factor |I|,
while the second is independent of the interval length. -/
def FiveLevels (J : ℕ) (D A : ℝ) : Prop :=
  ∀ b : Fin J → ℂ, (∀ k, ‖b k‖ ≤ 1) → ∀ t : ℝ, 0 < t →
    volume.real ({x | t < ‖weyl5 J b x‖} ∩ fiveBox D) ≤
      A * (4*D*(J:ℝ)^15/t^30 + (J:ℝ)^5/t^20)

def Proposition21 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ K : ℝ, 1 ≤ K ∧ ∀ J : ℕ, 0 < J → ∀ D : ℝ,
    ((J:ℝ)^4)⁻¹ ≤ 4*D → 4*D ≤ 1 → FiveLevels J D (K*(J:ℝ)^η)

def join : ℝ × Five ≃ᵐ Point :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 6 => ℝ) (Fin.last 5)).symm

theorem join_cast (z : ℝ) (x : Five) (i : Fin 5) : join (z,x) i.castSucc = x i := by
  change (Fin.last 5).insertNth (α := fun _ => ℝ) z x i.castSucc = _
  simpa only [Fin.succAbove_last_apply] using
    (Fin.last 5).insertNth_apply_succAbove (α := fun _ => ℝ) z x i

theorem join_last (z : ℝ) (x : Five) : join (z,x) (Fin.last 5) = z :=
  (Fin.last 5).insertNth_apply_same (α := fun _ => ℝ) z x

def twist {J : ℕ} (b : Fin J → ℂ) (z : ℝ) (k : Fin J) :=
  b k * e (z * ((k.val+1 : ℕ):ℝ)^6)

theorem twist_norm {J : ℕ} {b : Fin J → ℂ} (hb : ∀ k, ‖b k‖ ≤ 1)
    (z : ℝ) (k : Fin J) : ‖twist b z k‖ ≤ 1 := by
  have h : ∀ u, ‖e u‖ = 1 := by
    intro u
    unfold e
    rw [Complex.norm_exp]
    simp
  simpa only [twist,norm_mul,h,mul_one] using hb k

theorem slice_sum (J : ℕ) (b : Fin J → ℂ) (z : ℝ) (x : Five) :
    weyl J b (join (z,x)) = weyl5 J (twist b z) x := by
  apply Finset.sum_congr rfl
  intro k _
  unfold wave phase twist
  rw [Fin.sum_univ_castSucc,join_last]
  simp only [join_cast, Fin.val_castSucc, Fin.val_last, e, Complex.ofReal_add, mul_add,
    Complex.exp_add, mul_assoc]
  ring

theorem slice_volume {S : Set Point} (hs : MeasurableSet S) {R A : ℝ}
    (hr : 0 < R) (ha : 0 ≤ A) (hz : ∀ z x, join (z,x) ∈ S → |z| ≤ R)
    (hf : ∀ z, volume ((fun x => join (z,x)) ⁻¹' S) ≠ ∞)
    (bound : ∀ z, volume.real ((fun x => join (z,x)) ⁻¹' S) ≤ A) :
    volume.real S ≤ A * (2*R) := by
  have mp : MeasurePreserving join volume volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin 6 => ℝ) (Fin.last 5)).symm
  let I := Icc (-R) R
  have hi : MeasurableSet I := measurableSet_Icc
  have est : volume S ≤ ENNReal.ofReal A * volume I := by
    rw [← mp.measure_preimage_equiv S]
    change ((volume : Measure ℝ).prod (volume : Measure Five)) _ ≤ _
    rw [Measure.prod_apply (join.measurable hs)]
    have he : ENNReal.ofReal A * volume I =
        ∫⁻ z, I.indicator (fun _ => ENNReal.ofReal A) z := by
      rw [lintegral_indicator hi,setLIntegral_const]
    rw [he]
    refine lintegral_mono fun z => ?_
    by_cases h : z ∈ I
    · rw [indicator_of_mem h]
      exact (ENNReal.le_ofReal_iff_toReal_le (hf z) ha).mpr (bound z)
    · rw [indicator_of_notMem h]
      have hem : Prod.mk z ⁻¹' (join ⁻¹' S) = ∅ :=
        eq_empty_of_forall_notMem (fun x hx => h (abs_le.mp (hz z x hx)))
      rw [hem,measure_empty]
  have hi' : volume I ≠ ∞ := isCompact_Icc.measure_ne_top
  apply (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hi') est).trans_eq
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal ha]
  change A * volume.real (Icc (-R) R) = _
  rw [Real.volume_real_Icc_of_le (by linarith)]
  ring

def tails (J D t : ℝ) := J^15/t^30 + J^5/(D*t^20)

theorem slice_levels {J : ℕ} {D Δ A : ℝ} (hj : 0 < J) (hd : 0 < D)
    (hd' : 0 < Δ) (ha : 0 < A) (src : FiveLevels J D A)
    (b : Fin J → ℂ) (hb : ∀ k, ‖b k‖ ≤ 1) (t : ℝ) (ht : 0 < t) :
    volume.real ({y | t < ‖weyl J b y‖} ∩ window J D Δ (1/2)) /
      volume.real (window J D Δ (1/2)) ≤ A * tails J D t := by
  let S := {y | t < ‖weyl J b y‖} ∩ window J D Δ (1/2)
  have hs : MeasurableSet S :=
    (measurableSet_lt measurable_const (continuous_weyl J b).norm.measurable).inter
      measurableSet_Icc
  have hz (z x) (h : join (z,x) ∈ S) : |z| ≤ 2*Δ/(J:ℝ)^6 := by
    have h' := mem_window.mp h.2 (Fin.last 5)
    rw [join_last] at h'
    simpa [radii] using h'
  have sub (z : ℝ) : (fun x => join (z,x)) ⁻¹' S ⊆
      {x | t < ‖weyl5 J (twist b z) x‖} ∩ fiveBox D := by
    rintro x ⟨h₁,h₂⟩
    refine ⟨by simpa only [mem_ofPred_eq,slice_sum] using h₁,?_⟩
    simp only [fiveBox,mem_Icc,Pi.le_def,Pi.neg_apply,← forall_and,← abs_le]
    intro i
    have h := mem_window.mp h₂ i.castSucc
    simp only [join_cast] at h
    by_cases hi : i.val < 4
    · simpa [side,radii,hi] using h
    · simpa [side,radii,show i.val = 4 by omega] using h
  have fin (z : ℝ) := measure_ne_top_of_subset
    ((sub z).trans inter_subset_right) (isCompact_Icc.measure_ne_top (μ := volume))
  have bound (z : ℝ) := (measureReal_mono (sub z)
    (measure_ne_top_of_subset inter_subset_right isCompact_Icc.measure_ne_top)).trans
      (src _ (twist_norm hb z) t ht)
  rw [volume_window hj hd hd']
  apply (div_le_iff₀ (by positivity)).mpr
  refine (slice_volume hs (by positivity) (by positivity) hz fin bound).trans ?_
  unfold tails
  field_simp
  linarith [show 0 ≤ t^10 by positivity]

end GaussCircle.Dual.Wang
