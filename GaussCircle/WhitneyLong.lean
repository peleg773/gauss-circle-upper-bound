module

public import GaussCircle.Dual.WangProduct
public import GaussCircle.WhitneyPacking
public import GaussCircle.WhitneyLocalization

/-! Long rectangles in §6. The analytic input concerns projection
and square-sum decoupling at orders 16 and 9. Wang's estimate is
used on the individual factors before truncation. -/
set_option maxHeartbeats 1300000
@[expose] public noncomputable section
namespace GaussCircle.Sieve.Separation.Whitney
open MeasureTheory Set Dual.Wang
open scoped ENNReal

variable {J : ℕ} {D Δ N L A : ℝ} {S : Caps J} {i : Fin (depth J)}
  {μ : Measure Point} {b : Fin J → ℂ}

def sumNorm (b : Fin J → ℂ) (S : Caps J) (i : Fin (depth J)) (x : Point) : ℝ :=
  ‖∑ R ∈ rects S i, R.weight b i.val x‖

def localWeight (b : Fin J → ℂ) (S : Caps J) (i : Fin (depth J)) (w : Point → ℝ)
    (R : ↥(rects S i)) (x : Point) := w x * ‖R.val.weight b i.val x‖

def LongInput (μ : Measure Point) (b : Fin J → ℂ) (S : Caps J)
    (i : Fin (depth J)) (D Δ N L : ℝ) : Prop :=
  ∃ (ν : Measure Point) (w : Point → ℝ), Nonempty (Tiling ν (window J D Δ (1/2)) w L) ∧
    SplitBound μ ν (sumNorm b S i) (localWeight b S i w) N L

theorem continuous_weight (b : Fin J → ℂ) (R : Rect J) (n : ℕ) :
    Continuous (R.weight b n) :=
  (continuous_factor b _).mul (continuous_factor b _).star

def longCost (L A : ℝ) := (16*2^16 + 18*2^9) * L * L * price A

/-- Equation (39) from the two projection estimates and the degree-five
level bound at the padded length. No tail bound for products is assumed. -/
theorem long_estimate [IsFiniteMeasure μ] (hj : 0 < J) (hd : 0 < D) (hp : 0 < Δ)
    (ha : 0 < A) (hu : 4*D ≤ 1) (hl : D^(-(1/4:ℝ)) ≤ J*mesh i.val)
    (src : FiveLevels (pad (J*mesh i.val)) D A) (hb : ∀ k, ‖b k‖ ≤ 1)
    (np : 0 < N) (lp : 0 < L) (occ : (rects S i).Nonempty)
    (dec : LongInput μ b S i D Δ N L) :
    let x := J*mesh i.val
    TwoTails μ (fun y => ‖pairSum b S tag (some i) y‖)
      (longCost L A*x^15*N^(15/2:ℝ)) (longCost L A*x^5*N^5/D) := by
  intro x
  let : Nonempty ↥(rects S i) := occ.to_subtype
  obtain ⟨ν,w,⟨tiling⟩,split⟩ := dec
  let P := localWeight b S i w
  let a := price A*x^15
  let a' := price A*x^5/D
  have xp : 0 < x := mul_pos (Nat.cast_pos.mpr hj) (mesh_pos _)
  have ap : 0 ≤ a := by unfold a price; positivity
  have bp : 0 ≤ a' := by unfold a' price; positivity
  have meas (R : ↥(rects S i)) : Measurable (P R) :=
    tiling.wm.mul (continuous_weight b R.val i.val).norm.measurable
  have nn (R : ↥(rects S i)) : 0 ≤ P R := fun y => mul_nonneg (tiling.wn y) (norm_nonneg _)
  have tails (R : ↥(rects S i)) :
      (∀ z : ℝ, 0 < z → ν {y | z < P R y} ≠ ∞) ∧ TwoTails ν (P R) (L*a) (L*a') :=
    tiling.localized isCompact_Icc.measure_ne_top
      (continuous_weight b R.val i.val).norm.measurable (fun _ => norm_nonneg _) ap bp
      (product_levels hj hd hp ha hu hl src R.val hb)
  have h := twoTails_of_split (mul_nonneg lp.le ap) (mul_nonneg lp.le bp)
    np lp.le meas nn (fun R => (tails R).1) (fun R => (tails R).2) split
  dsimp only at h
  rw [show (fun y => ‖pairSum b S tag (some i) y‖) = sumNorm b S i by
    funext y; rw [expand]; rfl]
  convert h using 1 <;> unfold longCost <;> dsimp only [a,a'] <;> ring

end GaussCircle.Sieve.Separation.Whitney
