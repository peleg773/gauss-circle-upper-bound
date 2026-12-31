module

public import GaussCircle.Dual.WangSlice
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! Triangular translations on the four periodic coordinates of the Wang box. -/
@[expose] public noncomputable section
namespace GaussCircle.Dual.Wang
open MeasureTheory Set

private theorem periodic_slice {f : ℝ → ℝ} (hf : Function.Periodic f 1) (c : ℝ) :
    (∫ r in Icc (-(1/2 : ℝ)) (1/2), f (r + c)) =
      ∫ r in Icc (-(1/2 : ℝ)) (1/2), f r := by
  have h : -(1/2 : ℝ) ≤ 1/2 := by norm_num
  rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le h, ← intervalIntegral.integral_of_le h,
    intervalIntegral.integral_comp_add_right,
    show (1/2 : ℝ) + c = -(1/2) + c + 1 by ring,
    hf.intervalIntegral_add_eq _ (-(1/2)), show -(1/2 : ℝ) + 1 = 1/2 by norm_num]

set_option backward.isDefEq.respectTransparency false in
private theorem volume_eq_of_slices {D : ℝ} (i : Fin 5) (hi : i.val < 4)
    {A B : Set Five} (ha : MeasurableSet A) (hb : MeasurableSet B)
    (h : ∀ z : Five, (∫ r in Icc (-(1/2 : ℝ)) (1/2),
      A.indicator (1 : Five → ℝ) (Function.update z i r)) =
      ∫ r in Icc (-(1/2 : ℝ)) (1/2), B.indicator (1 : Five → ℝ) (Function.update z i r)) :
    volume (A ∩ fiveBox D) = volume (B ∩ fiveBox D) := by
  let μ : Fin 5 → Measure ℝ := fun j => volume.restrict (Icc (-side D j) (side D j))
  let (j : Fin 5) : IsFiniteMeasure (μ j) :=
    isFiniteMeasure_restrict.mpr isCompact_Icc.measure_ne_top
  have he : (volume : Measure Five).restrict (fiveBox D) = Measure.pi μ := by
    rw [fiveBox, ← Set.pi_univ_Icc]
    exact Measure.restrict_pi_pi (fun _ : Fin 5 => (volume : Measure ℝ)) _
  have vol (s : Set Five) (hs : MeasurableSet s) :
      volume (s ∩ fiveBox D) = ENNReal.ofReal (∫ x, s.indicator 1 x ∂Measure.pi μ) := by
    rw [integral_indicator_one hs, ofReal_measureReal, ← he, Measure.restrict_apply hs]
  have mp := (measurePreserving_piFinSuccAbove (n := 4) μ i).symm
  have int (s : Set Five) (hs : MeasurableSet s) :
      Integrable (s.indicator (1 : Five → ℝ)) (Measure.pi μ) :=
    (integrable_const (1 : ℝ)).indicator hs
  rw [vol A ha, vol B hb, ← mp.integral_comp' (A.indicator 1),
    ← mp.integral_comp' (B.indicator 1)]
  apply congrArg ENNReal.ofReal
  refine (integral_prod_symm _ (mp.integrable_comp_of_integrable (int A ha))).trans
    (Eq.trans ?_ (integral_prod_symm _ (mp.integrable_comp_of_integrable (int B hb))).symm)
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simpa only [Function.comp_apply, MeasurableEquiv.piFinSuccAbove_symm_apply,
    Fin.insertNthEquiv, Equiv.coe_fn_mk, Fin.update_insertNth, μ, side, hi, ite_true] using
      h (i.insertNth (α := fun _ => ℝ) 0 y)

/-- Remove the shifts in increasing order. At step `i` the lower coordinates
are unchanged and the higher outputs are constant on each `i`-slice. -/
theorem shear_volume {D : ℝ} (F : Five → Five) (hF : Continuous F)
    (last : ∀ x, F x 4 = x 4)
    (tri : ∀ i : Fin 5, i.val < 4 → ∀ x y : Five, (∀ j : Fin 5, i < j → x j = y j) →
      F x i - x i = F y i - y i)
    {S : Set Five} (hs : MeasurableSet S)
    (per : ∀ i : Fin 5, i.val < 4 → ∀ x : Five, Function.update x i (x i + 1) ∈ S ↔ x ∈ S) :
    volume ((F ⁻¹' S) ∩ fiveBox D) = volume (S ∩ fiveBox D) := by
  let G (n : ℕ) (x : Five) : Five := fun j => if j.val < n then x j else F x j
  have meas (n : ℕ) : MeasurableSet (G n ⁻¹' S) := by
    apply hs.preimage
    apply Continuous.measurable
    apply continuous_pi
    intro j
    by_cases hj : j.val < n
    · simpa only [G, ite_eq_left hj] using (continuous_apply j : Continuous fun x : Five => x j)
    · simp only [G, ite_eq_right hj]
      exact (continuous_apply j).comp hF
  have step (n : ℕ) (hn : n < 4) :
      volume ((G n ⁻¹' S) ∩ fiveBox D) = volume ((G (n+1) ⁻¹' S) ∩ fiveBox D) := by
    let i : Fin 5 := ⟨n, by omega⟩
    apply volume_eq_of_slices i hn (meas n) (meas (n+1))
    intro z
    let c := F z i - z i
    let w := G (n+1) z
    have coord (r : ℝ) (j : Fin 5) (hij : i ≤ j) :
        F (Function.update z i r) j - Function.update z i r j = F z j - z j := by
      by_cases hj : j.val < 4
      · apply tri j hj
        intro k hk
        exact Function.update_of_ne (lt_of_le_of_lt hij hk).ne' _ _
      · have hj4 : j = 4 := by omega
        rw [hj4, last, last, sub_self, sub_self]
    have slice (k : ℕ) (hk : k = n ∨ k = n+1) (r : ℝ) :
        G k (Function.update z i r) =
          Function.update w i (if n < k then r else r + c) := by
      funext j
      by_cases hji : j = i
      · subst j
        have ht := coord r i le_rfl
        rw [Function.update_self] at ht
        simp only [G, Function.update_self, show i.val = n from rfl]
        split
        · rfl
        · unfold c
          linarith
      rw [Function.update_of_ne hji]
      rcases lt_or_gt_of_ne hji with h | h
      · change j.val < n at h
        simp only [G, w, ite_eq_left (show j.val < k by omega),
          ite_eq_left (show j.val < n+1 by omega), Function.update_of_ne hji]
      · have ht := coord r j h.le
        change n < j.val at h
        rw [Function.update_of_ne hji] at ht
        simp only [G, w, ite_eq_right (show ¬ j.val < k by omega),
          ite_eq_right (show ¬ j.val < n+1 by omega)]
        exact sub_left_inj.mp ht
    let f : ℝ → ℝ := fun r => S.indicator 1 (Function.update w i r)
    have hp : Function.Periodic f 1 := by
      intro r
      have hr := per i hn (Function.update w i r)
      rw [Function.update_self, Function.update_idem] at hr
      unfold f
      by_cases h : Function.update w i r ∈ S
      · rw [indicator_of_mem (hr.mpr h), indicator_of_mem h, Pi.one_apply, Pi.one_apply]
      · rw [indicator_of_notMem (mt hr.mp h), indicator_of_notMem h]
    have ind (k : ℕ) (x : Five) :
        (G k ⁻¹' S).indicator (1 : Five → ℝ) x = S.indicator 1 (G k x) :=
      Set.indicator_comp_right (g := (1 : Five → ℝ)) (G k)
    simp only [ind, slice n (.inl rfl), slice (n+1) (.inr rfl),
      lt_self_iff_false, Nat.lt_succ_self, ite_false, ite_true]
    exact periodic_slice hp c
  have eq (n : ℕ) (hn : n ≤ 4) :
      volume ((G 0 ⁻¹' S) ∩ fiveBox D) = volume ((G n ⁻¹' S) ∩ fiveBox D) := by
    induction n with
    | zero => rfl
    | succ n ih => exact (ih (by omega)).trans (step n hn)
  have h0 : G 0 = F := by funext x j; simp [G]
  have h4 : G 4 = id := by
    funext x j
    by_cases hj : j.val < 4
    · simp [G, hj]
    · simp [G, show j = 4 by omega, last]
  simpa only [h0, h4, preimage_id] using eq 4 le_rfl

end GaussCircle.Dual.Wang
