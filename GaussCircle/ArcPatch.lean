module

public import GaussCircle.ArcDirectional
public import GaussCircle.ArcSaddle
public import GaussCircle.SampleScales
public import Mathlib.Analysis.Calculus.ContDiff.Defs

/-! The sum (4) on a whole patch. The sites fill a fixed radial
and angular interval, with no denominator restriction. The coefficients
of the symbol are independent of the vertical variables U and V. -/
set_option maxHeartbeats 1400000
@[expose] public noncomputable section
namespace GaussCircle.Arc.Horizontal
open MeasureTheory Set Sampling CommonPrime

/-- A fixed patch before any maximal intervals are imposed. -/
structure Patch where
  L : ℝ
  offset : ℝ
  δ : ℝ
  radial : Interval
  slopes : Interval
  low : ℝ × ℝ
  high : ℝ × ℝ
  S : Finset Site
  symbol : ℝ × ℝ → ℂ
  height : ℕ

namespace Patch
variable (P : Patch)

def Q := Icc P.low P.high
def radialCoord (p : Site) : ℝ := (p.2:ℝ)/P.L
def slopeCoord (p : Site) : ℝ := ((p.1:ℝ)/p.2-P.offset)/P.δ
def phaseOffset (y : ℝ × ℝ) := P.offset + P.δ*y.2

def amplitude (y : ℝ × ℝ) (p : Site) :=
  P.symbol (P.radialCoord p,P.slopeCoord p) *
    osc (P.radialCoord p*y.1/(P.slopeCoord p-y.2))

/-- Rewriting the last term of the main phase on a positive patch. -/
theorem phase_identity (p : Site) (y : ℝ × ℝ) (hL : 0 < P.L) (hd : 0 < P.δ)
    (h : (p.1:ℝ)/p.2-P.phaseOffset y ≠ 0) :
    P.radialCoord p*y.1/(P.slopeCoord p-y.2) =
      p.2*(y.1*P.δ/P.L)/((p.1:ℝ)/p.2-P.phaseOffset y) := by
  have eq : P.slopeCoord p-y.2 = ((p.1:ℝ)/p.2-P.phaseOffset y)/P.δ := by
    unfold slopeCoord phaseOffset
    field_simp
    ring
  rw [eq,radialCoord]
  field_simp

def plain (y : ℝ × ℝ) := whole P.S (P.amplitude y)
def maximal (y : ℝ × ℝ) :=
  mean fun x => ((cuts P.S (P.phaseOffset y)).maximal (P.amplitude y)
    (x.1-x.2*P.phaseOffset y) x.2)^10

def size (W : ℝ) (f : ℝ × ℝ → ℝ) :=
  ((∫ y in P.Q, f y) / volume.real P.Q) ^ (1/10:ℝ) / W

/-- Physical parameters and bounded geometry for a positive patch.
B can depend on the fixed comparison constants. -/
structure Regular (T W Y t B : ℝ) : Prop where
  length : comparable B P.L (W*t)
  scale : P.δ = t^(-2:ℤ)
  offsetBound : |P.offset| ≤ B
  widthU : comparable B (P.high.1-P.low.1) Y
  widthV : comparable B (P.high.2-P.low.2) 1
  vertical : ∀ y ∈ P.Q, comparable B y.1 Y ∧ |y.2| ≤ B ∧ P.phaseOffset y ∈ Icc (0:ℝ) 1
  radialBound : ∀ x ∈ P.radial.val, comparable B x 1
  slopeBound : ∀ s ∈ P.slopes.val, |s| ≤ B ∧ ∀ y ∈ P.Q, comparable B (s-y.2) 1
  sites : ∀ p : Site, p ∈ P.S ↔ 0 < p.2 ∧ P.radialCoord p ∈ P.radial.val ∧
    P.slopeCoord p ∈ P.slopes.val
  smooth : ContDiff ℝ 2 P.symbol
  derivatives : ∀ n : ℕ, n ≤ 2 → ∀ x, ‖iteratedFDeriv ℝ n P.symbol x‖ ≤ 1
  hpos : 1 ≤ P.height
  bounds : bounded P.S P.height
  hmax : (P.height:ℝ) ≤ B*T^2
  count : (P.S.card:ℝ) ≤ B*T^4
  integrable : IntegrableOn P.plain P.Q
  cutIntegrable : IntegrableOn P.maximal P.Q

theorem plain_nonneg (W : ℝ) (hw : 0 < W) : 0 ≤ P.size W P.plain :=
  div_nonneg (Real.rpow_nonneg (div_nonneg
    (integral_nonneg fun _ => whole_nonneg ..) measureReal_nonneg) _) hw.le

theorem cutLoss_nonneg {C : ℝ} (cp : 0 < C) :
    0 ≤ cutLoss C P.height P.S.card := by
  have a := logCost_nonneg P.height
  have b := Real.log_nonneg (show 1 ≤ (P.S.card:ℝ)+3 by
    linarith [Nat.cast_nonneg (α:=ℝ) P.S.card])
  unfold cutLoss
  positivity

/-- The maximal norm is controlled by the uncut norm of exactly
the same patch and symbol. -/
theorem remove_cuts {C T W Y t B : ℝ} (cp : 0 < C) (dir : Directional C)
    (hw : 0 < W) (g : P.Regular T W Y t B) :
    P.size W P.maximal ≤ cutLoss C P.height P.S.card * P.size W P.plain := by
  let A := cutLoss C P.height P.S.card
  have ap : 0 ≤ A := P.cutLoss_nonneg cp
  have h (y : ℝ × ℝ) (hy : y ∈ P.Q) : P.maximal y ≤ A^10 * P.plain y :=
    all_cuts cp dir g.hpos (g.vertical y hy).2.2.1 (g.vertical y hy).2.2.2
      g.bounds (fun p hp => ((g.sites p).mp hp).1) (P.amplitude y)
  have int := setIntegral_mono_on g.cutIntegrable (g.integrable.const_mul (A^10))
    measurableSet_Icc h
  rw [integral_const_mul] at int
  have nn : 0 ≤ ∫ y in P.Q, P.maximal y := by
    unfold maximal mean
    exact integral_nonneg fun _ => integral_nonneg fun _ => integral_nonneg fun _ => by positivity
  have nn' : 0 ≤ ∫ y in P.Q, P.plain y := integral_nonneg fun _ => whole_nonneg ..
  refine (div_le_div_of_nonneg_right (Real.rpow_le_rpow (div_nonneg nn measureReal_nonneg)
    (div_le_div_of_nonneg_right int measureReal_nonneg) (by norm_num : (0:ℝ) ≤ 1/10)) hw.le).trans_eq ?_
  rw [mul_div_assoc,Real.mul_rpow (by positivity) (div_nonneg nn' measureReal_nonneg),
    ← Real.rpow_natCast_mul ap,show (↑(10:ℕ):ℝ)*(1/10) = 1 by norm_num,
    Real.rpow_one,mul_div_assoc]
  rfl

end Patch
end GaussCircle.Arc.Horizontal
