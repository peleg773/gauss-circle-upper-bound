/-
The derivative argument adapts R04CGZZMeanTaylor and R04CGZZMeanIncrements
from Marcin Bartosiak's gauss-circle-23-74 (Apache-2.0), extending them
to degree three and variable shift scales. See PROVENANCE.md.
-/
module

public import GaussCircle.Dual.Root

/-! The two Taylor expansions in §§7.2–7.3, with a uniform bound on
the *variation* of the weights for partial summation. -/
set_option maxHeartbeats 1000000
@[expose] public noncomputable section
namespace GaussCircle.Dual
open Finset CommonPrime Real

inductive Degree
  | three | six

def Degree.order : Degree → ℕ
  | .three => 3
  | .six => 6

def series : Degree → ℝ → ℝ
  | .three => fun x => 1 + x/2 - x^2/8 + x^3/16
  | .six => rootTaylor

def slope : Degree → ℝ → ℝ
  | .three => fun x => 1 - x/2 + 3*x^2/8
  | .six => slopeTaylor

theorem series_deriv (k : Degree) (x : ℝ) : HasDerivAt (series k) (slope k x/2) x := by
  cases k with
  | six => exact rootTaylor_jet x
  | three =>
    have d := hasDerivAt_id x
    have jet := ((((d.div_const 2).const_add 1).sub ((d.pow 2).div_const 8)).add
      ((d.pow 3).div_const 16))
    convert jet using 1 <;> try rfl
    dsimp only [slope, id_eq]
    ring

theorem slope_bound (k : Degree) {x : ℝ} (hx : 0 ≤ x) :
    |1/√(1+x)-slope k x| ≤ x^k.order := by
  cases k with
  | six =>
    obtain ⟨h, h'⟩ := inverse_sqrt_remainder hx
    rwa [show slope .six = slopeTaylor from rfl, abs_of_nonneg h]
  | three =>
    let u := √(1+x)-1
    have one : 1 ≤ √(1+x) := by
      simpa using sqrt_le_sqrt (by linarith only [hx] : 1 ≤ 1+x)
    have un : 0 ≤ u := sub_nonneg.mpr one
    have hp : 0 < 1+u := by positivity
    have he : √(1+x) = 1+u := by dsimp [u]; ring
    have hx' : x = u*(u+2) := by
      have sq := sq_sqrt (by linarith : 0 ≤ 1+x)
      rw [he] at sq
      nlinarith only [sq]
    rw [he,hx',abs_le]
    constructor
    · apply le_sub_iff_add_le.mpr
      apply (le_div_iff₀ hp).mpr
      apply sub_nonneg.mp
      dsimp only [slope, Degree.order]
      ring_nf
      positivity
    · apply sub_le_iff_le_add.mpr
      apply (div_le_iff₀ hp).mpr
      apply sub_nonneg.mp
      dsimp only [slope, Degree.order]
      ring_nf
      positivity

def remainder (k : Degree) (a q r : ℝ) := a * (√(1+r/q) - series k (r/q))

def derivative (k : Degree) (a q r : ℝ) := a / (2*q) * (1/√(1+r/q) - slope k (r/q))

theorem remainder_deriv (k : Degree) {a q r : ℝ} (hq : 0 < q) (hr : 0 ≤ r) :
    HasDerivAt (remainder k a q) (derivative k a q r) r := by
  have p : 0 < 1+r/q := by positivity
  have dr := (hasDerivAt_id r).div_const q
  have ds := (Real.hasDerivAt_sqrt p.ne').comp r (dr.const_add 1)
  have dt := (series_deriv k (r/q)).comp r dr
  convert (ds.sub dt).const_mul a using 1 <;> try rfl
  dsimp only [derivative, Function.comp_apply, id_eq]
  ring

theorem variation (k : Degree) {a q J C : ℝ} (ha : 0 ≤ a) (hq : 0 < q) (hJ : 0 < J)
    (scale : a * (J/q)^(k.order+1) ≤ 2*C) {j : ℝ} (hl : 0 ≤ j) (hu : j+1 ≤ J) :
    ‖osc (remainder k a q (j+1)) - osc (remainder k a q j)‖ ≤ (2*π*C)/J := by
  have jet (r) (hr : r ∈ Set.Icc (0:ℝ) J) :=
    (remainder_deriv k (a := a) hq hr.1).hasDerivWithinAt (s := Set.Icc 0 J)
  have bound (r) (hr : r ∈ Set.Icc (0:ℝ) J) : ‖derivative k a q r‖ ≤ C/J := by
    rw [derivative, Real.norm_eq_abs, abs_mul, abs_of_nonneg (show 0 ≤ a/(2*q) by positivity)]
    have hp := div_nonneg hr.1 hq.le
    calc
      _ ≤ a/(2*q)*(J/q)^k.order := mul_le_mul_of_nonneg_left
        ((slope_bound k hp).trans (pow_le_pow_left₀ hp
          (div_le_div_of_nonneg_right hr.2 hq.le) _)) (by positivity)
      _ = (a*(J/q)^(k.order+1))/2/J := by rw [pow_succ]; field_simp
      _ ≤ _ := div_le_div_of_nonneg_right (by linarith only [scale]) hJ.le
  have step := (convex_Icc (0:ℝ) J).norm_image_sub_le_of_norm_hasDerivWithin_le jet bound
    (show j ∈ Set.Icc (0:ℝ) J from ⟨hl, by linarith⟩)
    (show j+1 ∈ Set.Icc (0:ℝ) J from ⟨by linarith, hu⟩)
  simp only [add_sub_cancel_left, norm_one, mul_one, Real.norm_eq_abs] at step
  apply (osc_chord _ _).trans
  apply (mul_le_mul_of_nonneg_left step (by positivity : 0 ≤ 2*π)).trans_eq
  ring

end GaussCircle.Dual
