module

public import GaussCircle.VanDerCorputSecond

/-! Finite van der Corput differencing with zero extension at both ends. -/
@[expose] public noncomputable section
namespace GaussCircle.VanDerCorput

open Finset
open scoped ComplexConjugate

def overlap (s : Finset ℤ) (r : ℤ) : Finset ℤ := s.filter fun i => i+r ∈ s

theorem Consecutive.overlap {s : Finset ℤ} (hc : Consecutive s) (r : ℤ) :
    Consecutive (VanDerCorput.overlap s r) := by
  apply hc.cut
  intro i j k _ _ _ hij hjk hi hk
  exact hc hi hk (by omega) (by omega)

def corr (s : Finset ℤ) (f : ℤ → ℝ) (r : ℤ) : ℂ :=
  ∑ i ∈ overlap s r, e (f i - f (i+r))

theorem corr_zero (s : Finset ℤ) (f : ℤ → ℝ) : ‖corr s f 0‖ = s.card := by
  have he : overlap s 0 = s := by ext; simp [overlap]
  simp [corr, he, e]

private theorem e_sub (x y : ℝ) : e (x-y) = e x * conj (e y) := by
  rw [sub_eq_add_neg, e_add]
  unfold e
  rw [← Complex.exp_conj]
  simp [show (2 : ℂ) = 1+1 by norm_num, map_add]

private theorem cauchy (N H : Finset ℤ) (z : ℤ → ℤ → ℂ) :
    ‖∑ n ∈ N, ∑ h ∈ H, z n h‖ ^ 2 ≤ (N.card : ℝ) *
      ∑ h ∈ H, ∑ k ∈ H, ‖∑ n ∈ N, z n h * conj (z n k)‖ := by
  let w := fun n => ∑ h ∈ H, z n h
  have hcs : ‖∑ n ∈ N, w n‖ ^ 2 ≤ (N.card : ℝ) * ∑ n ∈ N, ‖w n‖ ^ 2 := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
    simpa using sum_mul_sq_le_sq_mul_sq N (fun _ => (1:ℝ)) (fun n => ‖w n‖)
  apply hcs.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have he : ((∑ n ∈ N, ‖w n‖ ^ 2 : ℝ) : ℂ) =
      ∑ h ∈ H, ∑ k ∈ H, ∑ n ∈ N, z n h * conj (z n k) := by
    rw [Complex.ofReal_sum]
    simp_rw [Complex.ofReal_pow, ← Complex.mul_conj']
    unfold w
    simp_rw [map_sum, Finset.sum_mul, Finset.mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  have hn : 0 ≤ ∑ n ∈ N, ‖w n‖ ^ 2 := by positivity
  rw [← Real.norm_of_nonneg hn, ← Complex.norm_real, he]
  exact norm_sum_le_of_le _ fun h _ => norm_sum_le _ _

private theorem triangle (H : Finset ℤ) (w : ℤ → ℤ → ℝ)
    (hsym : ∀ i j, w i j = w j i) (hp : ∀ i, 0 ≤ w i i)
    (C : ℝ) (h : ∀ i ∈ H, (∑ j ∈ H with i ≤ j, w i j) ≤ C) :
    (∑ i ∈ H, ∑ j ∈ H, w i j) ≤ 2 * (H.card : ℝ) * C := by
  let u := fun i j => if i ≤ j then w i j else 0
  have he (i j : ℤ) : w i j ≤ u i j + u j i := by
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [u, hij.le, hij.not_ge]
    · simpa [u] using hp i
    · simp [u, hji.le, hji.not_ge, hsym i j]
  have hu : (∑ i ∈ H, ∑ j ∈ H, u i j) ≤ H.card * C := by
    rw [← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro i hi
    simpa only [sum_filter, u] using h i hi
  have hv : (∑ i ∈ H, ∑ j ∈ H, u j i) ≤ H.card * C := by
    rw [sum_comm]
    exact hu
  refine (sum_le_sum fun i _ => sum_le_sum fun j _ => he i j).trans ?_
  simp_rw [sum_add_distrib]
  linarith

/-- With shifts 0,...,K, bound the square of the exponential sum by a
sum of absolute correlations, including the diagonal r=0. The hypotheses
on N express that it contains every translate of the summation set. -/
theorem differencing (s N : Finset ℤ) (f : ℤ → ℝ) (K : ℤ) (hK : 0 ≤ K)
    (hn : ∀ i ∈ s, ∀ h ∈ Icc 0 K, i-h ∈ N) :
    ((K : ℝ) + 1) * ‖∑ i ∈ s, e (f i)‖ ^ 2 ≤
      2 * (N.card : ℝ) * ∑ r ∈ Icc 0 K, ‖corr s f r‖ := by
  let H := Icc (0 : ℤ) K
  let z := fun (n h : ℤ) => if n+h ∈ s then e (f (n+h)) else 0
  let w := fun (h k : ℤ) => ‖∑ n ∈ N, z n h * conj (z n k)‖
  have hcard : (H.card : ℝ) = (K : ℝ) + 1 := by
    unfold H
    rw [card_Icc_cast hK, Int.cast_zero, sub_zero]
  have he (h) (hh : h ∈ H) : (∑ n ∈ N, z n h) = ∑ i ∈ s, e (f i) := by
    unfold z
    rw [← sum_filter]
    refine sum_bij (fun n _ => n+h) (fun n h => (mem_filter.mp h).2)
      (fun a _ b _ hab => by omega) ?_ (fun _ _ => rfl)
    intro i hi
    refine ⟨i-h, mem_filter.mpr ⟨hn i hi h hh, ?_⟩, by omega⟩
    simpa using hi
  have hsum : ‖∑ n ∈ N, ∑ h ∈ H, z n h‖ = (H.card : ℝ) * ‖∑ i ∈ s, e (f i)‖ := by
    rw [sum_comm, sum_congr rfl he, sum_const, nsmul_eq_mul, norm_mul, Complex.norm_natCast]
  have hcorr (h) (hh : h ∈ H) (k : ℤ) : w h k = ‖corr s f (k-h)‖ := by
    unfold w corr
    congr 1
    let p := fun n => n+h ∈ s ∧ n+k ∈ s
    rw [show (∑ n ∈ N, z n h * conj (z n k)) =
        ∑ n ∈ N with p n, e (f (n+h) - f (n+k)) by
      rw [sum_filter]
      refine sum_congr rfl fun n _ => ?_
      by_cases a : n+h ∈ s <;> by_cases b : n+k ∈ s <;> simp [p, z, a, b, e_sub]]
    refine sum_bij (fun n _ => n+h) ?_ (fun a _ b _ hab => by omega) ?_ ?_
    · intro n hn'
      obtain ⟨a,b⟩ := (mem_filter.mp hn').2
      exact mem_filter.mpr ⟨a, by rw [show n+h+(k-h) = n+k by omega]; exact b⟩
    · intro i hi
      obtain ⟨a,b⟩ := mem_filter.mp hi
      refine ⟨i-h, mem_filter.mpr ⟨hn i a h hh, ?_⟩, by omega⟩
      unfold p
      rw [sub_add_cancel, show i-h+k = i+(k-h) by omega]
      exact ⟨a,b⟩
    · intro n _
      rw [show n+h+(k-h) = n+k by omega]
  have hsym (i j : ℤ) : w i j = w j i := by
    unfold w
    rw [← Complex.norm_conj (∑ n ∈ N, z n i * conj (z n j)), map_sum]
    simp [mul_comm]
  have hrow (i) (hi : i ∈ H) :
      (∑ j ∈ H with i ≤ j, w i j) ≤ ∑ r ∈ H, ‖corr s f r‖ := by
    let t := H.filter fun j => i ≤ j
    have hsub : t.image (fun j => j-i) ⊆ H := by
      intro r hr
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hr
      obtain ⟨hj,hij⟩ := mem_filter.mp hj
      have a := mem_Icc.mp hi
      have b := mem_Icc.mp hj
      exact mem_Icc.mpr (by omega)
    rw [sum_congr rfl (fun j _ => hcorr i hi j)]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => norm_nonneg _))
    rw [sum_image (by intro a _ b _ h; dsimp at h; omega : Set.InjOn (fun j : ℤ => j-i) ↑t)]
  have htri := triangle H w hsym (fun i => norm_nonneg _) _ hrow
  have hs := (cauchy N H z).trans (mul_le_mul_of_nonneg_left htri (by positivity))
  rw [hsum, hcard] at hs
  have hk : 0 < (K : ℝ) + 1 := by positivity
  apply (mul_le_mul_iff_of_pos_left hk).mp
  convert hs using 1 <;> ring

end GaussCircle.VanDerCorput
