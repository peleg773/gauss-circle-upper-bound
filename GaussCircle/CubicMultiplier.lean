module

public import GaussCircle.CubicSieveBox

/-! Size and variation of the inverse smoothing multiplier on the cubic moment curve. -/
@[expose] public noncomputable section
open MeasureTheory
namespace GaussCircle.Cubic.Smoothing

def invWeight (J k : ℕ) : ℂ := (↑(boxVol J / 2) : ℂ) / multiplier J (k+1)

theorem invWeight_le {J k : ℕ} (hk : k < J) : ‖invWeight J k‖ ≤ 1 := by
  have hJ := Nat.zero_lt_of_lt hk
  have hv := half_pos (boxVol_pos hJ)
  have hm := multiplier_lb hJ (Nat.succ_le_of_lt hk)
  rw [invWeight, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hv]
  exact (div_le_one (hv.trans_le hm)).mpr hm

/-- The coordinate of degree d contributes at most d / (24 J) to a single step. -/
private theorem phase_step {J n : ℕ} (hn : n < J) {y : Point} (hy : y ∈ box J 0) :
    |phase (n+1) y - phase n y| ≤ 1 / (4 * (J : ℝ)) := by
  have hJ := Nat.zero_lt_of_lt hn
  have hmax : max |(↑(n+1) : ℝ)| |(n : ℝ)| ≤ J := by
    rw [abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)]
    exact max_le (Nat.cast_le.mpr (Nat.succ_le_of_lt hn)) (Nat.cast_le.mpr hn.le)
  have hstep : |(↑(n+1) : ℝ) - n| = 1 := by
    rw [Nat.cast_add_one, add_sub_cancel_left, abs_one]
  unfold phase
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i : Fin 3, (↑(i.val+1) : ℝ) / (24 * J) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hi : |y i| ≤ width J i := by simpa using mem_box.mp hy i
      have hp := abs_pow_sub_pow_le (↑(n+1) : ℝ) (n : ℝ) (i.val+1)
      rw [hstep, one_mul, Nat.add_sub_cancel] at hp
      rw [← mul_sub, abs_mul]
      refine (mul_le_mul hi (hp.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hmax _) (Nat.cast_nonneg _)))
        (abs_nonneg _) (width_pos hJ i).le).trans_eq ?_
      rw [width, pow_succ]
      field_simp
    _ = _ := by
      rw [← Finset.sum_div]
      norm_num [Fin.sum_univ_succ]
      ring

private theorem multiplier_step {J n : ℕ} (hn : n < J) :
    ‖multiplier J (n+1) - multiplier J n‖ ≤ 2 / (J : ℝ) * boxVol J := by
  have hi (m : ℕ) : IntegrableOn (wave m) (box J 0) :=
    (continuous_wave m).continuousOn.integrableOn_compact isCompact_Icc
  have he (x : ℝ) : e x = CommonPrime.osc x := by
    rw [e, CommonPrime.osc, mul_comm _ (x : ℂ)]
  rw [multiplier, multiplier, ← integral_sub (hi _) (hi _),
    ← volume_box (Nat.zero_lt_of_lt hn) 0]
  refine norm_setIntegral_le_of_norm_le_const isCompact_Icc.measure_lt_top ?_
  intro y hy
  rw [wave, wave, he, he]
  refine (Dual.osc_chord _ _).trans ?_
  calc
    _ ≤ 2 * 4 * (1 / (4 * (J : ℝ))) := by
      gcongr
      · exact Real.pi_le_four
      · exact phase_step hn hy
    _ = _ := by ring

theorem invWeight_step {J k : ℕ} (hk : k+1 < J) :
    ‖invWeight J k - invWeight J (k+1)‖ ≤ 100/(J:ℝ) := by
  have hJ := Nat.zero_lt_of_lt hk
  have hvol := boxVol_pos hJ
  have hv := half_pos hvol
  have h₁ := multiplier_lb hJ hk.le
  have h₂ := multiplier_lb hJ (Nat.succ_le_of_lt hk)
  rw [invWeight, invWeight, div_sub_div _ _ (norm_pos_iff.mp (hv.trans_le h₁))
    (norm_pos_iff.mp (hv.trans_le h₂)), mul_comm (multiplier J (k+1)), ← mul_sub,
    norm_div, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hv]
  calc
    _ ≤ boxVol J / 2 * (2 / (J : ℝ) * boxVol J) / (boxVol J / 2 * (boxVol J / 2)) :=
      div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (multiplier_step hk) hv.le)
        (mul_pos hv hv) (mul_le_mul h₁ h₂ hv.le (norm_nonneg _))
    _ = 4 / (J : ℝ) := by field_simp; norm_num
    _ ≤ _ := by gcongr; norm_num

end GaussCircle.Cubic.Smoothing
