module

public import GaussCircle.VanDerCorputMean
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.Pow

/-! Cancellation for the dual square-root phases. This file concerns
the dual sums themselves, independently of a transformation formula. -/
@[expose] public noncomputable section
namespace GaussCircle.SmallH

open VanDerCorput Real

private theorem root_jet (A b : ℝ) :
    OnPositive (fun x => -A*√x + b*x) (fun x => (-A/2)/√x + b) ∧
    OnPositive (fun x => (-A/2)/√x + b) (fun x => (A/4)/(√x)^3) ∧
    OnPositive (fun x => (A/4)/(√x)^3) (fun x => (-3*A/8)/(√x)^5) ∧
    OnPositive (fun x => (-3*A/8)/(√x)^5) (fun x => (15*A/16)/(√x)^7) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro x hx
  · have hd := ((Real.hasDerivAt_sqrt hx.ne').const_mul (-A)).add
      ((hasDerivAt_id' x).const_mul b)
    convert hd using 1
    ring
  · have hp : 0 < √x := by positivity
    have hd := ((hasDerivAt_const x (-A/2)).div (Real.hasDerivAt_sqrt hx.ne') hp.ne').add_const b
    convert hd using 1
    field_simp
    ring
  · have hp : 0 < √x := by positivity
    have hd := (hasDerivAt_const x (A/4)).div ((Real.hasDerivAt_sqrt hx.ne').pow 3)
      (pow_ne_zero 3 hp.ne')
    convert hd using 1
    simp only [Pi.pow_apply]
    field_simp
    ring
  · have hp : 0 < √x := by positivity
    have hd := (hasDerivAt_const x (-3*A/8)).div ((Real.hasDerivAt_sqrt hx.ne').pow 5)
      (pow_ne_zero 5 hp.ne')
    convert hd using 1
    simp only [Pi.pow_apply]
    field_simp
    ring

private theorem root_fourth {U X N R : ℝ} (hU : 0 < U) (hx : U ≤ X) (hX : X ≤ 2*U)
    (hn : 1 ≤ N) (hr : 1 ≤ R) (he : R^7 * √U = (√N)^7)
    (x : ℝ) (h : x ∈ Set.Icc (N/32) (N+1)) :
    1/(256*R^7) ≤ (15*√X/16)/(√x)^7 ∧ (15*√X/16)/(√x)^7 ≤ 1048576/R^7 := by
  have h₁ : 0 < N := by linarith
  have h₂ : 0 < R := by linarith
  have h₃ : 0 < x := by linarith [h.1]
  have h₄ : 0 < X := by linarith
  have hu : √x ≤ 2*√N := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, sq_sqrt h₃.le, sq_sqrt h₁.le]
    linarith [h.2]
  have hl : √N ≤ 6*√x := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, sq_sqrt h₁.le, sq_sqrt h₃.le]
    linarith [h.1]
  have hu₇ := pow_le_pow_left₀ (sqrt_nonneg _) hu 7
  have hl₇ := pow_le_pow_left₀ (sqrt_nonneg _) hl 7
  rw [mul_pow, ← he] at hu₇
  rw [mul_pow, ← he] at hl₇
  have hX' : √X ≤ 2*√U := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, sq_sqrt h₄.le, sq_sqrt hU.le]
    linarith
  have h₅ := mul_le_mul_of_nonneg_left (sqrt_le_sqrt hx) (show 0 ≤ R^7 by positivity)
  have h₆ := mul_le_mul_of_nonneg_left hX' (show 0 ≤ R^7 by positivity)
  have h₇ : 0 ≤ (√x)^7 := by positivity
  constructor <;> rw [div_le_div_iff₀ (by positivity) (by positivity)] <;>
    linarith only [hu₇, hl₇, h₅, h₆, h₇]

/-- Fourth derivative cancellation at exactly the square-root dual scale.
An arbitrary real linear term accounts for translated denominators. -/
theorem root_sum {U X N R : ℝ} (hU : 0 < U) (hx : U ≤ X) (hX : X ≤ 2*U)
    (hn : 1 ≤ N) (hr : 1 ≤ R) (hrn : R^4 ≤ N) (he : R^7 * √U = (√N)^7)
    (b : ℝ) {s : Finset ℤ} (hc : Consecutive s)
    (hs : ∀ i ∈ s, N/32 ≤ (i : ℝ) ∧ (i : ℝ) ≤ N) :
    R * ‖∑ i ∈ s, e (√(X*i) - b*i)‖ ^ 2 ≤ 13000000 * N^2 := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := root_jet (√X) b
  have h := Fourth.of_derivatives h₁ h₂ h₃ h₄ (by linarith : 0 < N/32) hs
    (root_fourth hU hx hX hn hr he)
  have hspan (i) (hi : i ∈ s) : 0 ≤ (i : ℝ) ∧ (i : ℝ) ≤ 0+N := by
    constructor <;> linarith [(hs i hi).1, (hs i hi).2]
  have hb := fourth_derivative hn hr hrn hspan hc h
  have hp := hU.trans_le hx
  have hneg (x : ℝ) : e (-√X*√x + b*x) = (starRingEnd ℂ) (e (√(X*x) - b*x)) := by
    rw [sqrt_mul hp.le]
    unfold e
    rw [← Complex.exp_conj]
    simp [show (2 : ℂ) = 1+1 by norm_num, map_add]
    congr 1
    ring
  simp only [hneg, ← map_sum, Complex.norm_conj] at hb
  exact hb

end GaussCircle.SmallH
