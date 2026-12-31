/-
Adapted from Marcin Bartosiak's gauss-circle-23-74 (Apache-2.0).
Modified for this project (module paths and Lean version). See PROVENANCE.md.
-/
module

public import GaussCircle.Recovery.CommonPrime.SplitPrime
public import GaussCircle.Recovery.ShortShift.Disk
public import Mathlib.NumberTheory.ArithmeticFunction.Zeta
public import Mathlib.NumberTheory.LegendreSymbol.ZModChar
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Tactic.Ring

set_option maxHeartbeats 2000000
@[expose] public section

noncomputable section
namespace ShortShift.Revision04.DiskDivisors
open Finset

private def chi : ArithmeticFunction ℤ :=
  ⟨fun n ↦ ZMod.χ₄ (n : ZMod 4), by simp⟩

private theorem chi_mult : chi.IsMultiplicative := by
  constructor
  · change ZMod.χ₄ ((1 : ℕ) : ZMod 4) = 1
    simp
  · intro a b _
    change ZMod.χ₄ ((a*b : ℕ) : ZMod 4) = ZMod.χ₄ (a : ZMod 4) * ZMod.χ₄ (b : ZMod 4)
    rw [Nat.cast_mul, map_mul]

private def divisorCoeff : ArithmeticFunction ℤ := ArithmeticFunction.zeta * chi

private theorem divisorCoeff_mult : divisorCoeff.IsMultiplicative :=
  ArithmeticFunction.isMultiplicative_zeta.natCast.mul chi_mult

private theorem divisorCoeff_apply (n : ℕ) :
    divisorCoeff n = ∑ d ∈ n.divisors, ZMod.χ₄ (d : ZMod 4) :=
  ArithmeticFunction.coe_zeta_mul_apply

private theorem divisorCoeff_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    divisorCoeff (p ^ k) = (CommonPrime.localCount p k : ℤ) := by
  rw [divisorCoeff_apply, Nat.sum_divisors_prime_pow hp]
  simp only [Nat.cast_pow, map_pow]
  rcases hp.eq_two_or_odd with rfl | ho
  · have hc : ZMod.χ₄ ((2 : ℕ) : ZMod 4) = 0 := by decide
    rw [hc, sum_range_succ']
    simp [CommonPrime.localCount]
  · by_cases hr : p % 4 = 1
    · have hc : ZMod.χ₄ (p : ZMod 4) = 1 := by
        rw [ZMod.χ₄_nat_eq_if_mod_four]
        simp [ho, hr]
      simp [hc, CommonPrime.localCount, hr]
    · have hthree : p % 4 = 3 := by omega
      have hc : ZMod.χ₄ (p : ZMod 4) = -1 := by
        rw [ZMod.χ₄_nat_eq_if_mod_four]
        simp [ho, hr]
      rw [hc, neg_one_geom_sum]
      by_cases hk : Odd k <;>
        simp [CommonPrime.localCount, hthree, Nat.even_add_one, Nat.not_even_iff_odd, hk]

/-- Jacobi's divisor formula for the actual Cartesian lattice shell. -/
theorem r₂_divisors (n : ℕ) (hn : n ≠ 0) :
    (CommonPrime.r₂ n : ℤ) = 4 * ∑ d ∈ n.divisors, ZMod.χ₄ (d : ZMod 4) := by
  rw [CommonPrime.r₂_factorization n hn, Nat.cast_mul, ← divisorCoeff_apply,
    ArithmeticFunction.IsMultiplicative.multiplicative_factorization divisorCoeff divisorCoeff_mult hn]
  congr 1
  unfold Finsupp.prod
  push_cast
  apply prod_congr rfl
  intro p hp
  exact (divisorCoeff_prime_pow (Nat.prime_of_mem_primeFactors hp) _).symm

theorem shell_divisors (n : ℕ) (hn : n ≠ 0) :
    (ShortShift.shellCount n : ℤ) = 4 * ∑ d ∈ n.divisors, ZMod.χ₄ (d : ZMod 4) :=
  r₂_divisors n hn

theorem closedCount_nat_divisors (q : ℕ) :
    (ShortShift.closedCount (q : ℝ) : ℤ) =
      1 + 4 * ∑ n ∈ Ioc 0 q, ∑ d ∈ n.divisors, ZMod.χ₄ (d : ZMod 4) := by
  induction q with
  | zero => simp [ShortShift.origin_count]
  | succ q ih =>
    rw [Nat.cast_succ, ShortShift.shell_jump, Nat.cast_add, ih,
      shell_divisors (q+1) (Nat.succ_ne_zero q), sum_Ioc_succ_top (Nat.zero_le q)]
    ring

/-- Every lattice point on an integral boundary is included at equality. -/
theorem closedCount_divisors (T : ℝ) (hT : 0 ≤ T) :
    (ShortShift.closedCount T : ℤ) =
      1 + 4 * ∑ n ∈ Ioc 0 ⌊T⌋₊, ∑ d ∈ n.divisors, ZMod.χ₄ (d : ZMod 4) := by
  have h : ShortShift.closedCount T = ShortShift.closedCount (⌊T⌋₊ : ℝ) := by
    rw [ShortShift.closedCount_floor T hT, ShortShift.closedCount_floor _ (by positivity),
      Nat.floor_natCast]
  rw [h]
  exact closedCount_nat_divisors _

/-- Sum a divisor weight over the positive hyperbola, with the boundary included. -/
theorem divisor_sum_floor (q : ℕ) (f : ℕ → ℤ) :
    (∑ n ∈ Ioc 0 q, ∑ d ∈ n.divisors, f d) =
      ∑ d ∈ Ioc 0 q, (q / d : ℕ) * f d := by
  have hdiv {n : ℕ} (hn : n ∈ Ioc 0 q) :
      n.divisors = (Ioc 0 q).filter (· ∣ n) := by
    obtain ⟨hn₀, hnq⟩ := mem_Ioc.mp hn
    ext d
    simp only [Nat.mem_divisors, mem_filter, mem_Ioc]
    constructor
    · rintro ⟨hd, _⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hd hn₀, (Nat.le_of_dvd hn₀ hd).trans hnq⟩, hd⟩
    · rintro ⟨_, hd⟩
      exact ⟨hd, hn₀.ne'⟩
  calc
    _ = ∑ n ∈ Ioc 0 q, ∑ d ∈ Ioc 0 q, if d ∣ n then f d else 0 := by
      apply sum_congr rfl
      intro n hn
      rw [hdiv hn, sum_filter]
    _ = ∑ d ∈ Ioc 0 q, ∑ n ∈ Ioc 0 q, if d ∣ n then f d else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro d _
      rw [← sum_filter]
      simp [Nat.Ioc_filter_dvd_card_eq_div]

theorem closedCount_divisor_floor (T : ℝ) (hT : 0 ≤ T) :
    (ShortShift.closedCount T : ℤ) =
      1 + 4 * ∑ d ∈ Ioc 0 ⌊T⌋₊, (⌊T⌋₊ / d : ℕ) * ZMod.χ₄ (d : ZMod 4) := by
  rw [closedCount_divisors T hT, divisor_sum_floor]

/-- The inclusive square carrying the hyperbola indicators. -/
theorem floor_sum_square (q : ℕ) (f : ℕ → ℤ) :
    (∑ d ∈ Ioc 0 q, (q / d : ℕ) * f d) =
      ∑ d ∈ Ioc 0 q, ∑ j ∈ Ioc 0 q, if d*j ≤ q then f d else 0 := by
  apply sum_congr rfl
  intro d hd
  have hdpos : 0 < d := (mem_Ioc.mp hd).1
  have he : (Ioc 0 q).filter (fun j ↦ d*j ≤ q) = Ioc 0 (q/d) := by
    ext j
    simp only [mem_filter, mem_Ioc]
    constructor
    · rintro ⟨⟨hj, _⟩, h⟩
      exact ⟨hj, (Nat.le_div_iff_mul_le hdpos).2 (by simpa [Nat.mul_comm] using h)⟩
    · rintro ⟨hj, h⟩
      exact ⟨⟨hj, h.trans (Nat.div_le_self _ _)⟩,
        by simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hdpos).1 h⟩
  rw [← sum_filter, he]
  simp

theorem closedCount_hyperbola (T : ℝ) (hT : 0 ≤ T) :
    (ShortShift.closedCount T : ℤ) =
      1 + 4 * ∑ d ∈ Ioc 0 ⌊T⌋₊, ∑ j ∈ Ioc 0 ⌊T⌋₊,
        if d*j ≤ ⌊T⌋₊ then ZMod.χ₄ (d : ZMod 4) else 0 := by
  rw [closedCount_divisor_floor T hT, floor_sum_square]

private theorem sum_Ioc_shift (q : ℕ) (f : ℕ → ℤ) :
    (∑ i ∈ Ioc 0 q, f i) = ∑ i ∈ range q, f (i+1) := by
  induction q with
  | zero => simp
  | succ q ih => rw [sum_Ioc_succ_top (Nat.zero_le q), sum_range_succ, ih]

/-- Shifted-range spelling used by the independent character hyperbola theorem. -/
theorem closedCount_hyperbola_range (T : ℝ) (hT : 0 ≤ T) :
    (ShortShift.closedCount T : ℤ) =
      1 + 4 * ∑ i ∈ range ⌊T⌋₊, ∑ j ∈ range ⌊T⌋₊,
        if (i+1)*(j+1) ≤ ⌊T⌋₊ then ZMod.χ₄ ((i+1 : ℕ) : ZMod 4) else 0 := by
  rw [closedCount_hyperbola T hT]
  simp_rw [sum_Ioc_shift]

end ShortShift.Revision04.DiskDivisors
