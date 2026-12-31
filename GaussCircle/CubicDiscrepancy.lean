module

public import GaussCircle.CubicTotal
public import GaussCircle.VanDerCorput

/-! A finite Fejér-kernel alternative to the Erdős–Turán step of Lemma 8.
It suffices to estimate positive frequencies up to 1/D when the tolerance
is at most D. There is no rounding or short-cutoff exception. -/

@[expose] public noncomputable section
namespace GaussCircle.Cubic

open Finset VanDerCorput
open scoped ComplexConjugate

private def kernel (N : ℕ) (x : ℝ) := ‖∑ i ∈ range N, e (i*x)‖^2

private theorem spike {N : ℕ} {x δ : ℝ} (hδ : 0 ≤ δ) (h : N*δ ≤ 1/16)
    (hsmall : δ ≤ 1/16) :
    ((near x δ).card:ℝ) * ((N:ℝ)^2/4) ≤ kernel N x := by
  rcases (near x δ).eq_empty_or_nonempty with hz | ⟨k,hk⟩
  · rw [hz, card_empty, Nat.cast_zero, zero_mul]
    exact sq_nonneg _
  have hcard : (near x δ).card ≤ 1 := by
    have hb : ((near x δ).card:ℝ) < 2 := by linarith [count_near x hδ]
    have ht : (near x δ).card < 2 := by exact_mod_cast hb
    omega
  have hx := mem_near.mp hk
  have hb : ‖(N:ℂ) - ∑ i ∈ range N, e (i*x)‖ ≤ (N:ℝ)/2 := by
    have he : (N:ℂ) = ∑ _i ∈ range N, (1:ℂ) := by simp
    rw [he, ← sum_sub_distrib]
    apply (norm_sum_le _ _).trans
    apply le_trans (b := ∑ _i ∈ range N, (1/2:ℝ))
    · apply sum_le_sum
      intro i hi
      have hi' : (i:ℝ) ≤ N := by exact_mod_cast (mem_range.mp hi).le
      have he' : e (i*(k:ℝ)) = 1 := by exact_mod_cast (e_int ((i:ℤ)*k))
      rw [← he']
      apply (e_lipschitz _ _).trans
      rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (i:ℝ))]
      have ht := mul_le_mul hi' hx (abs_nonneg _) (by positivity)
      linarith
    · rw [sum_const, nsmul_eq_mul, card_range]; linarith
  have hl := norm_sub_norm_le (N:ℂ) (∑ i ∈ range N, e (i*x))
  rw [Complex.norm_natCast] at hl
  have hn : (N:ℝ)/2 ≤ ‖∑ i ∈ range N, e (i*x)‖ := by linarith
  apply (mul_le_mul_of_nonneg_right (show ((near x δ).card:ℝ) ≤ 1 by exact_mod_cast hcard)
    (by positivity : 0 ≤ (N:ℝ)^2/4)).trans
  unfold kernel
  linarith [pow_le_pow_left₀ (by positivity : 0 ≤ (N:ℝ)/2) hn 2]

private theorem energy (L : Finset ℤ) (f : ℤ → ℝ) (N : ℕ) {K : ℝ} (hK : 0 ≤ K)
    (hf : ∀ v : ℕ, 0 < v → v ≤ N → ‖∑ l ∈ L, e (v*f l)‖ ≤ K) :
    ∑ l ∈ L, kernel N (f l) ≤ N * ((L.card:ℝ) + N*K) := by
  let z (l : ℤ) (i : ℕ) := e (i*f l)
  let w (i j : ℕ) := ‖∑ l ∈ L, z l i * conj (z l j)‖
  have he : ((∑ l ∈ L, kernel N (f l) : ℝ):ℂ) =
      ∑ i ∈ range N, ∑ j ∈ range N, ∑ l ∈ L, z l i * conj (z l j) := by
    rw [Complex.ofReal_sum]
    unfold kernel z
    simp_rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul, Finset.mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  have off (i j : ℕ) (hi : i ∈ range N) (hij : j < i) : w i j ≤ K := by
    have h := hf (i-j) (by omega) (by have := mem_range.mp hi; omega)
    have h' (l : ℤ) : z l i * conj (z l j) = e (((i-j:ℕ):ℝ)*f l) := by
      rw [Nat.cast_sub hij.le, sub_mul, sub_eq_add_neg, e_add]
      unfold z e
      rw [← Complex.exp_conj]
      norm_num [map_ofNat]
    unfold w
    simp_rw [h']
    exact h
  have pair (i : ℕ) (hi : i ∈ range N) (j : ℕ) (hj : j ∈ range N) :
      w i j ≤ (if i = j then (L.card:ℝ) else 0) + K := by
    rcases lt_trichotomy i j with h | rfl | h
    · have symm : w i j = w j i := by
        unfold w
        rw [← Complex.norm_conj (∑ l ∈ L, z l i * conj (z l j)), map_sum]
        simp [mul_comm]
      rw [symm, ite_eq_right h.ne, zero_add]
      exact off _ _ hj h
    · rw [ite_eq_left rfl]
      unfold w
      apply le_trans _ (le_add_of_nonneg_right hK)
      simpa [z, norm_mul] using norm_sum_le L (fun l => z l i * conj (z l i))
    · rw [ite_eq_right h.ne', zero_add]
      exact off _ _ hi h
  have hn : 0 ≤ ∑ l ∈ L, kernel N (f l) := sum_nonneg fun _ _ => sq_nonneg _
  rw [← Real.norm_of_nonneg hn, ← Complex.norm_real, he]
  apply (norm_sum_le _ _).trans
  apply le_trans (b := ∑ _i ∈ range N, ((L.card:ℝ) + N*K))
  · apply sum_le_sum
    intro i hi
    apply (norm_sum_le _ _).trans
    apply (sum_le_sum (pair i hi)).trans
    rw [sum_add_distrib, sum_ite_eq_of_mem _ i (fun _ => (L.card:ℝ)) hi, sum_const, nsmul_eq_mul,
      card_range]
  · rw [sum_const, nsmul_eq_mul, card_range]

/-- Explicit counting lemma for integers close to a finite list of reals. -/
theorem discrepancy (L : Finset ℤ) (f : ℤ → ℝ) {δ D K : ℝ}
    (hδ : 0 ≤ δ) (hd : δ ≤ D) (hD : 0 < D) (hK : 0 ≤ K)
    (hf : ∀ v : ℕ, 0 < v → (v:ℝ)*D ≤ 1 → ‖∑ l ∈ L, e (v*f l)‖ ≤ K) :
    (∑ l ∈ L, ((near (f l) δ).card:ℝ)) ≤ 128*L.card*D + 4*K := by
  rcases le_total (1/32) D with h | h
  · apply le_trans (sum_le_sum fun l _ => count_near (f l) hδ)
    rw [sum_const, nsmul_eq_mul]
    linarith [mul_le_mul_of_nonneg_left (show 1+2*δ ≤ 128*D by linarith)
      (by positivity : 0 ≤ (L.card:ℝ))]
  let N := ⌊1/(16*D)⌋₊
  have hN : (N:ℝ)*D ≤ 1/16 := by
    have hu := (le_div_iff₀ (by positivity : 0 < 16*D)).mp (Nat.floor_le (by positivity : 0 ≤ 1/(16*D)))
    unfold N; linarith
  have hn : 1 ≤ 32*N*D := by
    have hu := (div_lt_iff₀ (by positivity : 0 < 16*D)).mp (Nat.lt_floor_add_one (1/(16*D)))
    unfold N; linarith
  have hp : 0 < (N:ℝ) := by
    by_contra! ha
    linarith [mul_nonpos_of_nonpos_of_nonneg ha hD.le]
  have h₁ : (N:ℝ)*δ ≤ 1/16 := (mul_le_mul_of_nonneg_left hd hp.le).trans hN
  have h₂ := sum_le_sum (s := L) (fun l _ => spike (x := f l) hδ h₁ (by linarith))
  rw [← sum_mul] at h₂
  have h₃ := energy L f N hK (fun v hv hv' => hf v hv (by
    have hh : (v:ℝ) ≤ N := by exact_mod_cast hv'
    linarith [mul_le_mul_of_nonneg_right hh hD.le]))
  apply (mul_le_mul_iff_left₀ (show 0 < (N:ℝ)^2/4 by positivity)).mp
  apply (h₂.trans h₃).trans
  linarith [mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ (N:ℝ)*L.card)]

end GaussCircle.Cubic
