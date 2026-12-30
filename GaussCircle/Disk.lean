module

public import GaussCircle.Parameters
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Finite.Prod
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Interval.Set.OrdConnected

/-! Section 1. We work with real squared radius, include the boundary,
and use integer harmonic prefixes with the original denominator H. -/
@[expose] public noncomputable section
namespace GaussCircle

def disk (T : ℝ) : Set (ℤ × ℤ) :=
  {a | (a.1 : ℝ)^2 + (a.2 : ℝ)^2 ≤ T}

theorem disk_finite (T : ℝ) : (disk T).Finite := by
  let s := Set.Icc (-⌈Real.sqrt T⌉) ⌈Real.sqrt T⌉
  have hs : s.Finite := Set.finite_Icc _ _
  have coord (i : ℤ) (hi : (i : ℝ)^2 ≤ T) : i ∈ s := by
    have hr := (Real.abs_le_sqrt hi).trans (Int.le_ceil _)
    have hi' := abs_le.mp hr
    exact ⟨by exact_mod_cast hi'.1, by exact_mod_cast hi'.2⟩
  apply (hs.prod hs).subset
  intro a ha
  change (a.1 : ℝ)^2 + (a.2 : ℝ)^2 ≤ T at ha
  exact ⟨coord _ (by linarith [sq_nonneg (a.2 : ℝ)]), coord _ (by linarith [sq_nonneg (a.1 : ℝ)])⟩

def error (T : ℝ) : ℝ := ((disk T).ncard : ℝ) - Real.pi*T

def SquaredBound : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 4 ≤ T → |error T| ≤ C * T ^ (θ + ε)

def RadiusBound : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 2 ≤ r →
    |error (r^2)| ≤ C * r ^ (13/21 + ε)

theorem squared_iff_radius : SquaredBound ↔ RadiusBound := by
  constructor
  · intro h ε hε
    obtain ⟨C, hC, hc⟩ := h (ε/2) (by linarith)
    refine ⟨C, hC, fun r hr => ?_⟩
    have he : 13/21 + ε = 2 * (θ + ε/2) := by unfold θ; ring
    rw [he, Real.rpow_mul (by linarith : 0 ≤ r), Real.rpow_two]
    exact hc _ (by nlinarith)
  · intro h ε hε
    obtain ⟨C, hC, hc⟩ := h (2*ε) (by linarith)
    refine ⟨C, hC, fun T hT => ?_⟩
    have hT₀ : 0 ≤ T := by linarith
    have hb := hc (Real.sqrt T) ((Real.le_sqrt (by norm_num) hT₀).mpr (by linarith))
    rw [Real.sq_sqrt hT₀, Real.sqrt_eq_rpow, ← Real.rpow_mul hT₀,
      show 1/2 * (13/21 + 2*ε) = θ + ε by unfold θ; ring] at hb
    exact hb

inductive Phase
  | denomPlus | denomMinus | shiftPlus | shiftMinus

def Phase.eval (f : Phase) (T a : ℝ) : ℝ :=
  match f with
  | .denomPlus  => T / (4*a + 1)
  | .denomMinus => T / (4*a - 1)
  | .shiftPlus  => T / (4*a) + 1/4
  | .shiftMinus => T / (4*a) - 1/4

def e (t : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * t)

structure Block (T : ℝ) where
  M : ℝ
  H : ℝ
  stop : ℝ
  interval : Set ℝ
  phase : Phase
  Mpos : 0 < M
  Mle : M ≤ Real.sqrt T
  Hge : 1 ≤ H
  Hle : H ≤ M * T ^ (-θ)
  prefix_lo : H ≤ stop
  prefix_hi : stop ≤ 2*H
  connected : interval.OrdConnected
  inside : interval ⊆ Set.Icc M (2*M)

namespace Block
variable {T : ℝ} (b : Block T)

def m := Real.logb T b.M
def p := 1 + Real.logb T b.H - b.m

theorem rho (hT : 4 ≤ T) : T ^ b.p = b.H * T / b.M := by
  have ht : 0 < T := by linarith
  have ht' : T ≠ 1 := by linarith
  unfold p m
  rw [Real.rpow_sub ht, Real.rpow_add ht, Real.rpow_one, Real.rpow_logb ht ht'
    (show 0 < b.H by linarith [b.Hge]), Real.rpow_logb ht ht' b.Mpos, mul_comm T b.H]

theorem parameters (hT : 4 ≤ T) :
    b.m ≤ 1/2 ∧ b.p ≤ 29/42 ∧ 0 ≤ h b.p b.m := by
  have ht : 1 < T := by linarith
  have hh : 0 < b.H := by linarith [b.Hge]
  have h₁ : b.m ≤ 1/2 := by
    apply (Real.logb_le_iff_le_rpow ht b.Mpos).mpr
    rw [← Real.sqrt_eq_rpow]
    exact b.Mle
  have h₂ : Real.logb T b.H ≤ b.m + (-θ) := by
    apply (Real.logb_le_iff_le_rpow ht hh).mpr
    unfold m
    rw [Real.rpow_add (by linarith : 0 < T), Real.rpow_logb (by linarith : 0 < T)
      ht.ne' b.Mpos]
    exact b.Hle
  have h₃ := Real.logb_le_logb_of_le ht (by norm_num : (0:ℝ) < 1) b.Hge
  rw [Real.logb_one] at h₃
  unfold θ at h₂
  unfold h p
  exact ⟨h₁, by linarith, by linarith⟩

open scoped Classical in
def indices : Finset ℤ :=
  (Finset.Icc ⌈b.M⌉ ⌊2*b.M⌋).filter fun a => (a : ℝ) ∈ b.interval

theorem mem_indices (a : ℤ) : a ∈ b.indices ↔ (a : ℝ) ∈ b.interval := by
  simp only [indices, Finset.mem_filter, Finset.mem_Icc, Int.ceil_le, Int.le_floor]
  exact ⟨fun h => h.2, fun h => ⟨b.inside h, h⟩⟩

def harmonics : Finset ℤ := Finset.Ico ⌈b.H⌉ ⌈b.stop⌉

theorem mem_harmonics (j : ℤ) :
    j ∈ b.harmonics ↔ b.H ≤ (j : ℝ) ∧ (j : ℝ) < b.stop := by
  simp only [harmonics, Finset.mem_Ico, Int.ceil_le, Int.lt_ceil]

/-- Equation (1). Both sums are inside the complex norm. -/
def S : ℝ := (1/b.H) * ‖∑ j ∈ b.harmonics, ∑ a ∈ b.indices,
    e ((j : ℝ) * b.phase.eval T a)‖

end Block
end GaussCircle
