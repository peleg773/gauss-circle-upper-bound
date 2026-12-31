module

public import GaussCircle.Dual.WangSlice

/-! Reduce the five-variable estimate to high levels with the last coefficient zero. -/
@[expose] public noncomputable section
namespace GaussCircle.Dual.Wang
open MeasureTheory

def HighFive (J : ℕ) (D A : ℝ) : Prop :=
  ∀ b : Fin J → ℂ, (∀ k, ‖b k‖ ≤ 1) → (∀ k, k.val + 1 = J → b k = 0) → ∀ t : ℝ, Real.sqrt J < t →
    volume.real ({x | t < ‖weyl5 J b x‖} ∩ fiveBox D) ≤
      A * (4*D*(J:ℝ)^15/t^30 + (J:ℝ)^5/t^20)

private theorem volume_fiveBox {D : ℝ} (hd : 0 < D) : volume.real (fiveBox D) = 4*D := by
  have hs : -side D ≤ side D := by
    intro i
    exact neg_le_self (by unfold side; split <;> positivity)
  rw [fiveBox, measureReal_def, Real.volume_Icc_pi_toReal hs]
  norm_num [Fin.prod_univ_succ, side]
  ring

private theorem half_level {t y : ℝ} (ht : 0 < t) (hy : 0 ≤ y) {n : ℕ} (hn : n ≤ 30) :
    y / (t/2)^n ≤ 2^30 * (y / t^n) := by
  rw [div_pow, div_div_eq_mul_div, ← mul_div_assoc, mul_comm y]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hn) hy) (by positivity)

theorem five_of_high {J : ℕ} {D A : ℝ} (hj : 0 < J) (hd : 0 < D) (ha : 1 ≤ A)
    (h : HighFive J D A) : FiveLevels J D (2^30*A) := by
  intro b hb t ht
  suffices volume.real ({x | t < ‖weyl5 J b x‖} ∩ fiveBox D) ≤
      A * (4*D*(J:ℝ)^15/(t/2)^30 + (J:ℝ)^5/(t/2)^20) by
    apply this.trans
    rw [mul_comm (2^30 : ℝ) A, mul_assoc A, mul_add (2^30 : ℝ)]
    exact mul_le_mul_of_nonneg_left
      (add_le_add (half_level ht (by positivity) le_rfl)
        (half_level ht (by positivity) (by decide))) (zero_le_one.trans ha)
  rcases le_or_gt (t/2) (Real.sqrt J) with low | high
  · apply (measureReal_mono Set.inter_subset_right isCompact_Icc.measure_ne_top).trans
    apply (volume_fiveBox hd).le.trans
    refine le_trans ?_ (le_mul_of_one_le_left (by positivity) ha)
    refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    apply (le_div_iff₀ (by positivity)).mpr
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    calc
      (t/2)^30 ≤ (Real.sqrt J)^30 := pow_le_pow_left₀ (by positivity) low _
      _ = (J:ℝ)^15 := by rw [show 30 = 2*15 by rfl, pow_mul, Real.sq_sqrt (by positivity)]
  · let l : Fin J := ⟨J-1, by omega⟩
    let c (k : Fin J) : ℂ := if k = l then 0 else b k
    have hc (k) : ‖c k‖ ≤ 1 := by
      unfold c
      split
      · simp
      · exact hb k
    have last (k : Fin J) (hk : k.val + 1 = J) : c k = 0 := by
      have he : k = l := Fin.ext (by dsimp [l]; omega)
      simp [c, he]
    have err (x : Five) : ‖weyl5 J b x - weyl5 J c x‖ ≤ 1 := by
      unfold weyl5
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single_of_mem l (Finset.mem_univ l)]
      · have he (u : ℝ) : ‖e u‖ = 1 := by
          unfold e
          rw [Complex.norm_exp]
          simp
        simpa only [c, ite_eq_left rfl, zero_mul, sub_zero, norm_mul, he, mul_one] using hb l
      · intro k _ hk
        simp [c, hk]
    have one : 1 ≤ Real.sqrt J := Real.one_le_sqrt.mpr (by exact_mod_cast hj)
    have sub : {x | t < ‖weyl5 J b x‖} ∩ fiveBox D ⊆
        {x | t/2 < ‖weyl5 J c x‖} ∩ fiveBox D := by
      rintro x ⟨hx, hxD⟩
      refine ⟨?_, hxD⟩
      change t < ‖weyl5 J b x‖ at hx
      change t/2 < ‖weyl5 J c x‖
      linarith only [hx, one, high, (norm_sub_norm_le _ _).trans (err x)]
    exact (measureReal_mono sub
      (measure_ne_top_of_subset Set.inter_subset_right isCompact_Icc.measure_ne_top)).trans
      (h c hc last (t/2) high)

end GaussCircle.Dual.Wang
