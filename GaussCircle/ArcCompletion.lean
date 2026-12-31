module

public import GaussCircle.Dual.GridSieve
import Mathlib.NumberTheory.Harmonic.Bounds

/-! Completion of integer interval indicators on a fixed centered Fourier grid. -/

@[expose] public noncomputable section
namespace GaussCircle.Arc
open CommonPrime Real Finset

private theorem shift_interval (a b : ℤ) (x : ℝ) :
    ∑ v ∈ Icc a b, osc ((v : ℝ) * x) =
      osc (a * x) * ∑ j ∈ range (b + 1 - a).toNat, osc ((j : ℝ) * x) := by
  rw [mul_sum]
  symm
  refine sum_bij (fun j _ => a + j) ?_ (fun _ _ _ _ h => by omega) ?_ ?_
  · intro j hj
    have := mem_range.mp hj
    exact mem_Icc.mpr (by omega)
  · intro v hv
    obtain ⟨ha, hb⟩ := mem_Icc.mp hv
    exact ⟨(v - a).toNat, mem_range.mpr (by omega), by omega⟩
  · intro j _
    rw [Int.cast_add, Int.cast_natCast, add_mul, osc_add]

private theorem centered_orthogonality {N m : ℕ} (hm : m = 2 * N + 1)
    {d : ℤ} (hd : |d| < (m : ℤ)) :
    ∑ r ∈ Icc (-(N : ℤ)) N, osc ((r : ℝ) * ((d : ℝ) / m)) =
      if d = 0 then (m : ℂ) else 0 := by
  rw [shift_interval, show ((N : ℤ) + 1 - -↑N).toNat = m by omega]
  by_cases h : d = 0
  · simp [h, osc]
  have mp : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have ne : osc ((d : ℝ) / m) ≠ 1 := by
    intro he
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp he
    have eq : (d : ℝ) / m = k := by
      apply Complex.ofReal_injective
      rw [Complex.ofReal_intCast]
      exact mul_right_cancel₀ Complex.two_pi_I_ne_zero hk
    have dvd : (m : ℤ) ∣ d := ⟨k, by
      rw [mul_comm]
      exact_mod_cast (div_eq_iff mp.ne').mp eq⟩
    rw [← Int.natCast_natAbs] at hd
    exact h (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs dvd (by omega))
  simp_rw [osc_nat_mul]
  rw [geom_sum_eq ne, ← osc_nat_mul, mul_div_cancel₀ _ mp.ne', osc_int,
    sub_self, zero_div, mul_zero, ite_eq_right h]

private theorem interval_distance (a b : ℤ) (x : ℝ) :
    ‖∑ v ∈ Icc a b, osc ((v : ℝ) * x)‖ * integerDistance x ≤ 1 / 2 := by
  rw [shift_interval, norm_mul, osc_norm, one_mul]
  simpa only [Nat.Ico_zero_eq_range] using oscillation_distance 0 (b + 1 - a).toNat x

/-- The length bound controls the constant term while the distance bound
controls the same sum multiplied by the absolute row number. -/
private theorem coefficient_bound {m : ℕ} (hm : 0 < m) {a b r : ℤ}
    (hlen : (Icc a b).card ≤ m) (hr : |r| * 2 < (m : ℤ)) :
    ‖(∑ v ∈ Icc a b, osc ((v : ℝ) * -((r : ℝ) / m))) / (m : ℂ)‖ ≤
      2 / (|(r : ℝ)| + 1) := by
  let x : ℝ := -((r : ℝ) / m)
  have mp : 0 < (m : ℝ) := by positivity
  have hx : |x| = |(r : ℝ)| / m := by
    unfold x
    rw [abs_neg, abs_div, abs_of_pos mp]
  have small : |x| < 1 / 2 := by
    rw [hx, div_lt_div_iff₀ mp (by norm_num), one_mul]
    exact_mod_cast hr
  have hrnd : round x = 0 :=
    round_eq_zero_iff.mpr ⟨(abs_lt.mp small).1.le, (abs_lt.mp small).2⟩
  have hd := interval_distance a b x
  rw [integerDistance, hrnd, Int.cast_zero, sub_zero, hx, ← mul_div_assoc,
    div_le_iff₀ mp] at hd
  have ht : ‖∑ v ∈ Icc a b, osc ((v : ℝ) * x)‖ ≤ (m : ℝ) := by
    apply (norm_sum_le _ _).trans
    simpa only [osc_norm, sum_const, nsmul_eq_mul, mul_one] using
      (show ((Icc a b).card : ℝ) ≤ m by exact_mod_cast hlen)
  rw [norm_div, Complex.norm_natCast, div_le_div_iff₀ mp (by positivity)]
  linarith only [hd, ht, mp]

private theorem weight_sum (N : ℕ) :
    ∑ r ∈ Icc (-(N : ℤ)) N, 2 / (|(r : ℝ)| + 1) ≤
      10 * (1 + Real.log (2 * N + 2)) := by
  let S := Icc (-(N : ℤ)) N
  have maps : ∀ r ∈ S, Int.natAbs r ∈ range (N + 1) := by
    intro r hr
    obtain ⟨lo, hi⟩ := mem_Icc.mp hr
    exact mem_range.mpr (by omega)
  have fibers (j : ℕ) : (S.filter fun r => r.natAbs = j).card ≤ 2 := by
    apply le_trans _ (card_le_two (a := (j : ℤ)) (b := -(j : ℤ)))
    apply card_le_card
    intro r hr
    have := (mem_filter.mp hr).2
    simp only [mem_insert, mem_singleton]
    omega
  let f (j : ℕ) : ℝ := 2 / ((j : ℝ) + 1)
  calc
    _ = ∑ j ∈ range (N + 1), ∑ _r ∈ S with _r.natAbs = j, f j := by
      rw [sum_fiberwise_of_maps_to' maps f]
      simp only [S, f, Nat.cast_natAbs, Int.cast_abs]
    _ ≤ ∑ j ∈ range (N + 1), 2 * f j := by
      refine sum_le_sum fun j _ => ?_
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast fibers j) (by unfold f; positivity)
    _ = 4 * (harmonic (N + 1) : ℝ) := by
      rw [harmonic, Rat.cast_sum, mul_sum]
      refine sum_congr rfl fun j _ => ?_
      simp [f, div_eq_mul_inv]
      ring
    _ ≤ _ := by
      have hh := harmonic_le_one_add_log (N + 1)
      have hl := Real.log_le_log (by positivity : (0 : ℝ) < ↑(N + 1 : ℕ))
        (show ((N + 1 : ℕ) : ℝ) ≤ 2 * N + 2 by push_cast; linarith [(Nat.cast_nonneg (α := ℝ) N)])
      have hn : 0 ≤ Real.log (2 * N + 2) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) N])
      linarith only [hh, hl, hn]

private theorem reconstruct {N m : ℕ} (hm : m = 2 * N + 1) {a b z : ℤ}
    (ha : -(N : ℤ) ≤ a) (hb : b ≤ N) (hz : |z| ≤ (N : ℤ)) :
    (if z ∈ Icc a b then (1 : ℂ) else 0) =
      ∑ r ∈ Icc (-(N : ℤ)) N,
        ((∑ v ∈ Icc a b, osc ((v : ℝ) * -((r : ℝ) / m))) / (m : ℂ)) *
          osc ((r : ℝ) / m * z) := by
  have phase (r v : ℤ) :
      osc ((v : ℝ) * -((r : ℝ) / m)) * osc ((r : ℝ) / m * z) =
        osc ((r : ℝ) * (((z - v : ℤ) : ℝ) / m)) := by
    rw [← osc_add, Int.cast_sub]
    congr 1
    ring
  have delta (v : ℤ) (hv : v ∈ Icc a b) :
      ∑ r ∈ Icc (-(N : ℤ)) N, osc ((r : ℝ) * (((z - v : ℤ) : ℝ) / m)) =
        if z = v then (m : ℂ) else 0 := by
    obtain ⟨lo, hi⟩ := mem_Icc.mp hv
    have h := abs_le.mp hz
    rw [centered_orthogonality hm (show |z - v| < (m : ℤ) from abs_lt.mpr (by omega))]
    simp only [sub_eq_zero]
  simp_rw [div_mul_eq_mul_div (b := (m : ℂ)), sum_mul, phase]
  rw [← sum_div, sum_comm, sum_congr rfl delta, sum_ite_eq]
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  split <;> simp [hm0]

/-- Complete every integer interval on the same frequency grid with a
common summable envelope for all choices of the two endpoints. -/
theorem complete_interval (N : ℕ) :
    ∃ (F : Finset ℝ) (w : ℝ → ℝ), (∀ t ∈ F, 0 ≤ w t) ∧
      (∑ t ∈ F, w t) ≤ 10 * (1 + Real.log (2 * N + 2)) ∧
      ∀ l u : ℤ, ∃ c : ℝ → ℂ, (∀ t ∈ F, ‖c t‖ ≤ w t) ∧
        ∀ z : ℤ, |z| ≤ (N : ℤ) →
          (if l ≤ z ∧ z ≤ u then (1 : ℂ) else 0) = ∑ t ∈ F, c t * osc (t * z) := by
  let m := 2 * N + 1
  have hm : 0 < m := by unfold m; omega
  have mp : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  let S := Icc (-(N : ℤ)) N
  let freq (r : ℤ) : ℝ := r / (m : ℝ)
  let w (t : ℝ) := 2 / (|t * m| + 1)
  have inj : Set.InjOn freq S := by
    intro r _ s _ eq
    exact Int.cast_injective (α := ℝ) ((div_left_inj' mp).mp eq)
  have row (r : ℤ) : w (freq r) = 2 / (|(r : ℝ)| + 1) := by
    unfold w freq
    rw [div_mul_cancel₀ _ mp]
  refine ⟨S.image freq, w, fun t _ => by unfold w; positivity, ?_, ?_⟩
  · rw [sum_image inj]
    simp_rw [row]
    exact weight_sum N
  intro l u
  let a := max l (-(N : ℤ))
  let b := min u (N : ℤ)
  have ha : -(N : ℤ) ≤ a := le_max_right _ _
  have hb : b ≤ (N : ℤ) := min_le_right _ _
  let c (t : ℝ) := (∑ v ∈ Icc a b, osc ((v : ℝ) * -t)) / (m : ℂ)
  refine ⟨c, ?_, ?_⟩
  · intro t ht
    obtain ⟨r, hr, rfl⟩ := mem_image.mp ht
    obtain ⟨lo, hi⟩ := mem_Icc.mp hr
    have hr' : |r| ≤ (N : ℤ) := abs_le.mpr ⟨lo, hi⟩
    have hlen : (Icc a b).card ≤ m := by
      rw [Int.card_Icc]
      unfold m
      omega
    rw [row]
    exact coefficient_bound hm hlen (by unfold m; omega : |r| * 2 < (m : ℤ))
  intro z hz
  have hz' := abs_le.mp hz
  have mem : l ≤ z ∧ z ≤ u ↔ z ∈ Icc a b := by
    simp only [mem_Icc, a, b, max_le_iff, le_min_iff, hz'.1, hz'.2, and_true]
  rw [sum_image inj]
  simp only [mem]
  exact reconstruct (N := N) (m := m) rfl ha hb hz

end GaussCircle.Arc
