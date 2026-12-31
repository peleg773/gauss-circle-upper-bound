module

public import GaussCircle.Dual.WangThreshold
public import GaussCircle.WhitneyGrid

/-! The localized inputs in degree five from [Wa, §2.1] and their
summation. Frequencies k/J use the same right-hand convention as §6.
In y coordinates the first four directions contain J^4, J^3, J^2, J
periods. The measure divides out their product. -/
set_option maxHeartbeats 1200000
@[expose] public noncomputable section
namespace GaussCircle.Dual.Wang
open MeasureTheory Sieve.Separation.Whitney Finset

variable {J a : ℕ} {D L t : ℝ}

def capMeasure (J : ℕ) : Measure Five :=
  ENNReal.ofReal (1/(J:ℝ)^10) • volume

def capSum (b : Fin J → ℂ) (S : Finset (Fin J)) (y : Five) :=
  ∑ k ∈ S, b k * e (∑ i, y i * ((k.val+1 : ℕ):ℝ)^(i.val+1))

/-- w is the modulus of the common cutoff. -/
def square5 (b : Fin J → ℂ) (w : Five → ℝ) (a d j : ℕ) (y : Five) : ℝ :=
  w y ^ 2 * ∑ S ∈ pieces J a d j, ‖capSum b S y‖ ^ 2

def portion (b : Fin J → ℂ) (w : Five → ℝ) (a d j : ℕ) (L t : ℝ) :=
  let g := square5 b w a d j
  ∫ y in above g (t^2*(mesh d)^2/L), g y^8 ∂capMeasure J

/-- The analytic assumptions after localization. The last two fields
are the outer inequality of [JO, Lemma 12.3] and the two tenth-moment
bounds of [JO, Lemma 12.4], respectively. The cutoff and the canonical
width are common to the estimates. -/
structure CapsAt (b : Fin J → ℂ) (a : ℕ) (w : Five → ℝ) (D L : ℝ) : Prop where
  depth_le : a ≤ Nat.log 2 J
  canonical : 1 ≤ 4*D*(J:ℝ)^5*(mesh a)^5 ∧ 4*D*(J:ℝ)^5*(mesh a)^5 ≤ 32
  cutoff : ∀ y, 0 ≤ w y ∧ w y ≤ 1
  outer : ∀ t : ℝ, Real.sqrt J < t →
    t^16 * volume.real ({y | t < ‖weyl5 J b y‖} ∩ fiveBox D) ≤
      L * ∑ d ∈ range (a+1), ∑ j ∈ range (2^d), portion b w a d j L t
  moments : ∀ d ≤ a, ∀ j < 2^d,
    CapMoments (capMeasure J) (square5 b w a d j) (mesh d) J D L

def tailCost (J D t : ℝ) := 4*D*J^15/t^14 + J^5/t^4

variable {b : Fin J → ℂ} {w : Five → ℝ}

theorem CapsAt.one_scale (h : CapsAt b a w D L)
    (hj : 0 < J) (hd : 0 < D) (hl : 1 ≤ L) (ht : 0 < t)
    {d : ℕ} (ha : d ≤ a) :
    (∑ j ∈ range (2^d), portion b w a d j L t) ≤ L^13 * tailCost J D t := by
  have per (j : ℕ) (hj' : j ∈ range (2^d)) :
      portion b w a d j L t ≤ L^13*mesh d * tailCost J D t :=
    (h.moments d ha j (mem_range.mp hj')).bound (mesh_pos d) (Nat.cast_pos.mpr hj) hd hl ht
  refine (sum_le_sum per).trans_eq ?_
  rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, mesh]
  field_simp

theorem CapsAt.levels (h : CapsAt b a w D L)
    (hj : 0 < J) (hd : 0 < D) (hl : 1 ≤ L) (ht : Real.sqrt J < t) :
    volume.real ({y | t < ‖weyl5 J b y‖} ∩ fiveBox D) ≤
      ((depth J:ℝ)+1)*L^14 * (4*D*(J:ℝ)^15/t^30 + (J:ℝ)^5/t^20) := by
  have tp := (Real.sqrt_nonneg _).trans_lt ht
  have lp := zero_lt_one.trans_le hl
  have dyads : (a:ℝ)+1 ≤ (depth J:ℝ)+1 :=
    add_le_add (Nat.cast_le.mpr (h.depth_le.trans (Nat.le_add_right ..))) le_rfl
  have pos : 0 ≤ L^13 * tailCost J D t := by unfold tailCost; positivity
  have hs : (∑ d ∈ range (a+1), ∑ j ∈ range (2^d), portion b w a d j L t) ≤
      ((depth J:ℝ)+1)*(L^13 * tailCost J D t) := by
    refine (sum_le_sum (s := range (a+1)) (fun d hd' =>
      h.one_scale hj hd hl tp (Nat.le_of_lt_succ (mem_range.mp hd')))).trans ?_
    rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add_one]
    exact mul_le_mul_of_nonneg_right dyads pos
  apply (mul_le_mul_iff_of_pos_left (pow_pos tp 16)).mp
  exact (h.outer t ht).trans ((mul_le_mul_of_nonneg_left hs lp.le).trans_eq (by
    unfold tailCost
    field_simp))

end GaussCircle.Dual.Wang
