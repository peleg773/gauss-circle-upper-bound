module

public import GaussCircle.Dual.WangTranslate
public import GaussCircle.Dual.WangShear
public import GaussCircle.WhitneyRectangles
public import GaussCircle.VanDerCorput

/-! Apply Wang's Proposition 2.1 to a short subinterval of the original
sum. The change of variables, padding, and every translate of the box
are included. The sixth coordinate is arbitrary on each slice. -/
set_option maxHeartbeats 1200000
@[expose] public noncomputable section
namespace GaussCircle.Dual.Wang
open MeasureTheory Set Sieve Sieve.Separation.Whitney VanDerCorput
open scoped ENNReal

variable {J M : ℕ} {D Δ A r t : ℝ} {b : Fin J → ℂ}

theorem weyl5_period (c : Fin M → ℂ) (i : Fin 5) (x : Five) :
    weyl5 M c (Function.update x i (x i + 1)) = weyl5 M c x := by
  apply Finset.sum_congr rfl
  intro k _
  let f (j : Fin 5) := ((k.val+1 : ℕ):ℝ)^(j.val+1)
  have h (j : Fin 5) :
      Function.update x i (x i + 1) j * f j = x j * f j + if i = j then f i else 0 := by
    by_cases hj : j = i
    · subst j
      simp [add_mul]
    · simp [Function.update_of_ne hj,Ne.symm hj]
  change c k * e (∑ j, Function.update x i (x i + 1) j * f j) = _
  simp only [h,Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,ite_true,e_add]
  have one : e (f i) = 1 := by
    simpa [f] using e_int (((k.val:ℤ)+1)^(i.val+1))
  rw [one,mul_one]

theorem continuous_factor (b : Fin J → ℂ) (S : Finset (Fin J)) :
    Continuous (factor b S) :=
  continuous_finsetSum _ fun _ _ => continuous_const.mul (continuous_wave _)

theorem factor_slice (src : FiveLevels M D A) {S : Finset (Fin J)} (hS : Fits S r)
    (len : (J:ℝ)*r + 1 ≤ M) (hb : ∀ k, ‖b k‖ ≤ 1) (ht : 0 < t) (z : ℝ) :
    volume.real ({x | t < ‖factor b S (join (z,x))‖} ∩ fiveBox D) ≤
      A*(4*D*(M:ℝ)^15/t^30 + (M:ℝ)^5/t^20) := by
  obtain ⟨c,F,hc,cf,last,tri,eq⟩ := translate_factor S hS len b hb z
  let E := {x | t < ‖weyl5 M c x‖}
  have me : MeasurableSet E := by
    have cont : Continuous (weyl5 M c) := by unfold weyl5 e; fun_prop
    exact measurableSet_lt measurable_const cont.norm.measurable
  have per : ∀ i : Fin 5, i.val < 4 → ∀ x : Five, Function.update x i (x i + 1) ∈ E ↔ x ∈ E := by
    intro i _ x
    simp only [E,mem_ofPred_eq,weyl5_period]
  have h : {x | t < ‖factor b S (join (z,x))‖} = F ⁻¹' E := by
    ext x
    simp only [factor,mem_ofPred_eq,eq,mem_preimage,E]
  rw [h,measureReal_def,shear_volume F cf last tri me per]
  exact src c hc t ht

theorem factor_levels (hj : 0 < J) (hd : 0 < D) (hp : 0 < Δ) (ha : 0 < A)
    (src : FiveLevels M D A) {S : Finset (Fin J)} (hS : Fits S r)
    (len : (J:ℝ)*r + 1 ≤ M) (hb : ∀ k, ‖b k‖ ≤ 1) (ht : 0 < t) (c : Point) :
    volume.real ({y | t < ‖factor b S (y+c)‖} ∩ window J D Δ (1/2)) /
      volume.real (window J D Δ (1/2)) ≤ A * tails M D t := by
  let b' (k : Fin J) := b k * wave (k.val+1) c
  have hb' (k) : ‖b' k‖ ≤ 1 := by simpa only [b',norm_mul,norm_wave,mul_one] using hb k
  have eq (y : Point) : factor b S (y+c) = factor b' S y := by
    unfold factor b'
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [wave_add]
    ring
  simp only [eq]
  let E := {y | t < ‖factor b' S y‖} ∩ window J D Δ (1/2)
  have hs : MeasurableSet E :=
    (measurableSet_lt measurable_const (continuous_factor b' S).norm.measurable).inter
      measurableSet_Icc
  have hz (z x) (h : join (z,x) ∈ E) : |z| ≤ 2*Δ/(J:ℝ)^6 := by
    have h' := mem_window.mp h.2 (Fin.last 5)
    rw [join_last] at h'
    simpa [radii] using h'
  have sub (z : ℝ) : (fun x => join (z,x)) ⁻¹' E ⊆
      {x | t < ‖factor b' S (join (z,x))‖} ∩ fiveBox D := by
    rintro x ⟨h₁,h₂⟩
    refine ⟨h₁,?_⟩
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
      (factor_slice src hS len hb' ht z)
  rw [volume_window hj hd hp]
  apply (div_le_iff₀ (by positivity)).mpr
  refine (slice_volume hs (by positivity) (by positivity) hz fin bound).trans ?_
  unfold tails
  field_simp
  linarith only [show 0 ≤ (M:ℝ)^5*t^10 by positivity]

end GaussCircle.Dual.Wang
