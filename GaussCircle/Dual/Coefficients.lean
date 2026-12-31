module

public import GaussCircle.Dual.Rows
public import GaussCircle.DiscreteSieve

/-! Center the first four Taylor coefficients modulo one. The fifth
and sixth tests in the sieve must remain Euclidean. -/
set_option maxHeartbeats 1000000
@[expose] public noncomputable section
namespace GaussCircle.Dual
open Finset CommonPrime

def coeffs (T ω : ℝ) (s : ℕ × ℕ) : Sieve.Point :=
  let q := (s.2 : ℝ)
  let a := amplitude T s
  ![a/(2*q)-ω, -a/(8*q^2), a/(16*q^3), -5*a/(128*q^4),
    7*a/(256*q^5), -21*a/(1024*q^6)]

def winding (x : Sieve.Point) (i : Fin 6) : ℤ :=
  if i.val < 4 then round (x i) else 0

def center (x : Sieve.Point) : Sieve.Point := fun i => x i - (winding x i : ℝ)

theorem centered_located {D D' : ℝ} {x : Sieve.Point} (h5 : |x 4| ≤ D) (h6 : |x 5| ≤ D') :
    Sieve.Located D D' (center x) := by
  intro i
  by_cases h : i.val < 4
  · simp only [center,winding,ite_eq_left h]
    exact abs_sub_round _
  · have hi : i = 4 ∨ i = 5 := by omega
    rcases hi with rfl | rfl
    · simpa [center, winding] using h5
    · simpa [center, winding] using h6

theorem osc_eq_e (t : ℝ) : osc t = e t := by
  unfold osc e
  rw [mul_comm (t:ℂ)]

theorem wave_center (n : ℕ) (x : Sieve.Point) : Sieve.wave n (center x) = Sieve.wave n x := by
  let m : ℤ := ∑ i : Fin 6, winding x i * (n : ℤ)^(i.val+1)
  have he : Sieve.phase n (center x) = Sieve.phase n x + (↑(-m) : ℝ) := by
    simp only [Sieve.phase, center, sub_mul, sum_sub_distrib, m]
    push_cast
    ring
  rw [Sieve.wave, Sieve.wave, he, ← osc_eq_e, ← osc_eq_e, osc_add, osc_int, mul_one]

theorem eval_six (T ω : ℝ) (s : ℕ × ℕ) (r : ℕ) :
    Sieve.phase r (coeffs T ω s) = poly .six T ω s r := by
  rw [sixth_formula, cubic_formula]
  norm_num [Sieve.phase, coeffs, Fin.sum_univ_succ]
  ring

def prefixWeight (J j : ℕ) (k : Fin J) : ℂ := if k.val < j then 1 else 0

theorem prefix_norm (J j : ℕ) (k : Fin J) : ‖prefixWeight J j k‖ ≤ 1 := by
  unfold prefixWeight
  split <;> simp

theorem weyl_prefix (T ω : ℝ) (s : ℕ × ℕ) {j J : ℕ} (hj : j ≤ J) :
    Sieve.weyl J (prefixWeight J j) (center (coeffs T ω s)) =
      ∑ r ∈ Icc 1 j, osc (poly .six T ω s r) := by
  let g (n : ℕ) := Sieve.wave n (center (coeffs T ω s))
  have filt : (range J).filter (fun n => n < j) = range j := by
    ext n
    simp only [mem_filter, mem_range]
    omega
  have he : Sieve.weyl J (prefixWeight J j) (center (coeffs T ω s)) =
      ∑ n ∈ range J, (if n < j then (1:ℂ) else 0) * g (n+1) :=
    Fin.sum_univ_eq_sum_range (fun n => (if n < j then (1:ℂ) else 0) * g (n+1)) J
  rw [he]
  simp only [ite_mul,one_mul,zero_mul,← sum_filter,filt,positive_shift_range]
  apply sum_congr rfl
  intro r _
  rw [show g r = _ from wave_center r (coeffs T ω s), Sieve.wave, eval_six, osc_eq_e]

/-- Pair tests on the Taylor coefficients in §7.2, dropping the first
three tests and retaining an integer winding in the fourth. -/
def closePair (J : ℕ) (x y : Sieve.Point) : Prop :=
  (∃ n : ℤ, |x 3 - y 3 - n| ≤ ((J : ℝ)^4)⁻¹) ∧
  |x 4 - y 4| ≤ ((J : ℝ)^5)⁻¹ ∧ |x 5 - y 5| ≤ ((J : ℝ)^6)⁻¹

theorem close_of_near {x y : Sieve.Point} {J : ℕ}
    (h : Sieve.near J (center x) (center y)) : closePair J x y := by
  obtain ⟨n,_,hn⟩ := h 3
  obtain ⟨a,ha,ha'⟩ := h 4
  obtain ⟨b,hb,hb'⟩ := h 5
  refine ⟨⟨n + winding x 3 - winding y 3, ?_⟩, ?_, ?_⟩
  · push_cast
    rw [show x 3 - y 3 - ((n : ℝ) + winding x 3 - winding y 3) =
      center x 3 - center y 3 - n by unfold center; ring]
    exact hn
  · simpa [ha (by decide),center,winding] using ha'
  · simpa [hb (by decide),center,winding] using hb'

theorem count_projection {ι : Type*} [Fintype ι] (J : ℕ) (x : ι → Sieve.Point) :
    Sieve.spacingPairs J (fun i => center (x i)) ≤
      Sieve.pairCount (fun i j => closePair J (x i) (x j)) := by
  classical
  unfold Sieve.spacingPairs Sieve.pairCount
  apply sum_le_sum
  intro i _
  apply card_le_card
  intro j hj
  exact mem_filter.mpr ⟨mem_univ _, close_of_near (mem_filter.mp hj).2⟩

end GaussCircle.Dual
