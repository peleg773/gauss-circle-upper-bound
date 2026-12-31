module

public import GaussCircle.Recovery.CommonPrime.Geometric

/-! A finite Fourier double sieve on a centered grid. Each of the two
pair counts includes the diagonal and all repeated labels. -/

@[expose] public noncomputable section
namespace GaussCircle.Dual.Pair
open CommonPrime Real Finset
open scoped ComplexConjugate

private def gridRows (m : ℕ) : Finset ℤ :=
  (range m).image fun r : ℕ => (r : ℤ) - ↑(m / 2)

private theorem mem_gridRows {m : ℕ} {r : ℤ} (hr : |r| * 2 < (m : ℤ)) :
    r ∈ gridRows m := by
  have hp := le_abs_self r
  have hn := neg_le_abs r
  exact mem_image.mpr ⟨(r + ↑(m / 2)).toNat, mem_range.mpr (by omega), by omega⟩

private theorem grid_orthogonality {m : ℕ} (hm : 0 < m) {d : ℤ} (hd : |d| < (m : ℤ)) :
    ∑ r ∈ gridRows m, osc ((r : ℝ) * ((d : ℝ) / m)) = if d = 0 then (m : ℂ) else 0 := by
  unfold gridRows
  rw [sum_image (by intro a _ b _ h; simpa using h)]
  by_cases h : d = 0
  · simp [h, osc]
  have mp : 0 < (m : ℝ) := by positivity
  have ne : osc ((d : ℝ) / m) ≠ 1 := by
    intro he
    have hc := osc_chord ((d : ℝ) / m)
    rw [he, sub_self, norm_zero, integerDistance] at hc
    have eq : (d : ℝ) / m = ↑(round ((d : ℝ) / m)) :=
      sub_eq_zero.mp (abs_nonpos_iff.mp (by linarith only [hc]))
    have small : |(d : ℝ) / m| < 1 := by
      rw [abs_div, abs_of_pos mp, div_lt_one mp]
      exact_mod_cast hd
    rw [eq] at small
    have hz : round ((d : ℝ) / m) = 0 := Int.abs_lt_one_iff.mp (by exact_mod_cast small)
    rw [hz, Int.cast_zero] at eq
    exact div_ne_zero (Int.cast_ne_zero.mpr h) mp.ne' eq
  simp_rw [Int.cast_sub, Int.cast_natCast, sub_mul, sub_eq_add_neg, osc_add, osc_nat_mul]
  rw [← sum_mul, geom_sum_eq ne, ← osc_nat_mul, mul_div_cancel₀ _ mp.ne',
    osc_int, sub_self, zero_div, zero_mul, ite_eq_right h]

/-- Expanding the square over the full grid leaves only column pairs
with equal labels. The individual coefficients have norm at most one. -/
private theorem grid_energy {β : Type*} (I : Finset β) {m : ℕ} (hm : 0 < m)
    (q : β → ℤ) (hq : ∀ j ∈ I, |q j| * 2 < (m : ℤ))
    (b : β → ℂ) (hb : ∀ j ∈ I, ‖b j‖ ≤ 1) :
    ∑ r ∈ gridRows m, ‖∑ j ∈ I, b j * osc ((r : ℝ) * q j / m)‖ ^ 2 ≤
      (m : ℝ) * (((I ×ˢ I).filter fun z => q z.1 = q z.2).card : ℝ) := by
  let z (r : ℤ) (j : β) := b j * osc ((r : ℝ) * q j / m)
  have expand : ((∑ r ∈ gridRows m, ‖∑ j ∈ I, z r j‖ ^ 2 : ℝ) : ℂ) =
      ∑ t ∈ I ×ˢ I, ∑ r ∈ gridRows m, z r t.1 * conj (z r t.2) := by
    rw [Complex.ofReal_sum, sum_product]
    simp_rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, sum_mul, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  have pair (j k : β) (hj : j ∈ I) (hk : k ∈ I) :
      ∑ r ∈ gridRows m, z r j * conj (z r k) =
        if q j = q k then b j * conj (b k) * m else 0 := by
    have hd : |q j - q k| < (m : ℤ) := by
      linarith only [abs_sub (q j) (q k), hq j hj, hq k hk]
    have hconj (x : ℝ) : conj (osc x) = osc (-x) := (osc_neg x).symm
    have step (r : ℤ) : z r j * conj (z r k) =
        b j * conj (b k) * osc ((r : ℝ) * (((q j - q k : ℤ) : ℝ) / m)) := by
      unfold z
      rw [map_mul, hconj, Int.cast_sub, ← mul_div_assoc, mul_sub, sub_div,
        sub_eq_add_neg, osc_add]
      ring
    simp_rw [step]
    rw [← mul_sum, grid_orthogonality hm hd]
    simp only [sub_eq_zero, mul_ite, mul_zero]
  have energy : ((∑ r ∈ gridRows m, ‖∑ j ∈ I, z r j‖ ^ 2 : ℝ) : ℂ) =
      ∑ t ∈ (I ×ˢ I).filter (fun t => q t.1 = q t.2), b t.1 * conj (b t.2) * m := by
    rw [expand, sum_filter]
    exact sum_congr rfl fun t ht => pair _ _ (mem_product.mp ht).1 (mem_product.mp ht).2
  have hn : 0 ≤ ∑ r ∈ gridRows m, ‖∑ j ∈ I, z r j‖ ^ 2 :=
    sum_nonneg fun _ _ => sq_nonneg _
  rw [← Real.norm_of_nonneg hn, ← Complex.norm_real, energy, mul_comm (m : ℝ)]
  apply (norm_sum_le _ _).trans
  refine (sum_le_card_nsmul _ _ (m : ℝ) ?_).trans_eq (nsmul_eq_mul _ _)
  intro t ht
  obtain ⟨hj, hk⟩ := mem_product.mp (mem_filter.mp ht).1
  rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_natCast]
  exact mul_le_of_le_one_left (by positivity)
    ((mul_le_of_le_one_left (norm_nonneg _) (hb _ hj)).trans (hb _ hk))

/-- Discrete Fourier double sieve. Both label sets lie strictly inside
the centered interval of length `m`, so congruence there is equality. -/
theorem grid_sieve {α β : Type*} (S : Finset α) (I : Finset β) (m : ℕ) (hm : 0 < m)
    (p : α → ℤ) (q : β → ℤ) (hp : ∀ i ∈ S, |p i| * 2 < (m : ℤ))
    (hq : ∀ j ∈ I, |q j| * 2 < (m : ℤ)) (a : α → ℂ) (b : β → ℂ)
    (ha : ∀ i ∈ S, ‖a i‖ ≤ 1) (hb : ∀ j ∈ I, ‖b j‖ ≤ 1) :
    ‖∑ i ∈ S, ∑ j ∈ I, a i * b j * osc ((p i : ℝ) * q j / m)‖ ≤
      √(m : ℝ) * √(((S ×ˢ S).filter fun z => p z.1 = p z.2).card : ℝ) *
        √(((I ×ˢ I).filter fun z => q z.1 = q z.2).card : ℝ) := by
  let c (r : ℤ) := ((S.filter fun i => p i = r).card : ℝ)
  let F (r : ℤ) := ∑ j ∈ I, b j * osc ((r : ℝ) * q j / m)
  have maps (i : α) (hi : i ∈ S) : p i ∈ gridRows m := mem_gridRows (hp i hi)
  have collect (f : ℤ → ℝ) : ∑ i ∈ S, f (p i) = ∑ r ∈ gridRows m, c r * f r := by
    simpa only [c, sum_const, nsmul_eq_mul] using (sum_fiberwise_of_maps_to' maps f).symm
  have count : ∑ r ∈ gridRows m, c r ^ 2 =
      (((S ×ˢ S).filter fun z => p z.1 = p z.2).card : ℝ) := by
    simp only [sq, ← collect c]
    rw [card_filter, sum_product, sum_comm (s := S) (t := S), Nat.cast_sum]
    exact sum_congr rfl fun i _ => by simp only [c, card_filter]
  calc
    _ ≤ ∑ i ∈ S, ‖F (p i)‖ := by
      apply (norm_sum_le _ _).trans
      refine sum_le_sum fun i hi => ?_
      simp_rw [mul_assoc, ← mul_sum]
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (ha i hi)
    _ = ∑ r ∈ gridRows m, c r * ‖F r‖ := collect fun r => ‖F r‖
    _ ≤ √(∑ r ∈ gridRows m, c r ^ 2) * √(∑ r ∈ gridRows m, ‖F r‖ ^ 2) :=
      Real.sum_mul_le_sqrt_mul_sqrt _ c (fun r => ‖F r‖)
    _ ≤ _ := by
      rw [count]
      apply (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (grid_energy I hm q hq b hb))
        (sqrt_nonneg _)).trans_eq
      rw [Real.sqrt_mul (Nat.cast_nonneg _), mul_left_comm, ← mul_assoc]

end GaussCircle.Dual.Pair
