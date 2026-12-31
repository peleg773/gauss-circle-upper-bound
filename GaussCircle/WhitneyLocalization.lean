module

public import GaussCircle.WhitneyFamily

/-! Transfer uniform two-power tail bounds on translated windows to a weighted
function on the full space. Only its positive superlevels need be finite. -/
@[expose] public noncomputable section
namespace GaussCircle.Sieve.Separation.Whitney
open MeasureTheory Set
open scoped ENNReal

/-- A countable cover by translates of a window, with summable costs for
both powers of the local weight bound. -/
structure Tiling (ν : Measure Point) (W : Set Point) (w : Point → ℝ) (L : ℝ) where
  c : ℕ → Point
  a : ℕ → ℝ
  b : ℕ → ℝ
  an : ∀ n, 0 ≤ a n
  bp : ∀ n, 0 < b n
  wn : 0 ≤ w
  wm : Measurable w
  bound : ∀ n, ∀ y ∈ W, w (y + c n) ≤ b n
  cover : ∀ E : Set Point, MeasurableSet E → ν E ≤
    ∑' n, ENNReal.ofReal (a n * (volume.real ({y | y + c n ∈ E} ∩ W) / volume.real W))
  decay : Summable (fun n => a n * (b n ^ 15 + b n ^ 10))
  mass : (∑' n, a n * (b n ^ 15 + b n ^ 10)) ≤ L

theorem Tiling.localized {ν : Measure Point} {W : Set Point} {w f : Point → ℝ} {L A B : ℝ}
    (g : Tiling ν W w L) (wf : volume W ≠ ∞) (fm : Measurable f) (fn : 0 ≤ f)
    (ha : 0 ≤ A) (hb : 0 ≤ B)
    (tails : ∀ c : Point, ∀ z : ℝ, 0 < z →
      volume.real ({y | z < f (y+c)} ∩ W) / volume.real W ≤ A / z^15 + B / z^10) :
    (∀ z : ℝ, 0 < z → ν {x | z < w x * f x} ≠ ∞) ∧
      TwoTails ν (fun x => w x * f x) (L*A) (L*B) := by
  let d := fun n => g.a n * (g.b n ^ 15 + g.b n ^ 10)
  have dn (n : ℕ) : 0 ≤ d n :=
    mul_nonneg (g.an n) (add_nonneg (pow_nonneg (g.bp n).le _) (pow_nonneg (g.bp n).le _))
  have hL : 0 ≤ L := (tsum_nonneg dn).trans g.mass
  have est (z : ℝ) (hz : 0 < z) :
      ν {x | z < w x * f x} ≤ ENNReal.ofReal (L * (A / z^15 + B / z^10)) := by
    let r := A / z^15 + B / z^10
    have rn : 0 ≤ r := by unfold r; positivity
    refine (g.cover _ (measurableSet_lt measurable_const (g.wm.mul fm))).trans ?_
    calc
      _ ≤ ∑' n, ENNReal.ofReal (d n * r) := by
        refine ENNReal.tsum_le_tsum fun n => ENNReal.ofReal_le_ofReal ?_
        have bp := g.bp n
        have sub : {y | z < w (y + g.c n) * f (y + g.c n)} ∩ W ⊆
            {y | z / g.b n < f (y + g.c n)} ∩ W := by
          rintro y ⟨hy, hw⟩
          refine ⟨(div_lt_iff₀' bp).mpr ?_, hw⟩
          exact lt_of_lt_of_le hy (mul_le_mul_of_nonneg_right (g.bound n y hw) (fn _))
        have vol := measureReal_mono sub (measure_ne_top_of_subset inter_subset_right wf)
        unfold d r
        rw [mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (g.an n)
        refine (div_le_div_of_nonneg_right vol measureReal_nonneg).trans
          ((tails (g.c n) _ (div_pos hz bp)).trans ?_)
        calc
          _ = g.b n ^ 15 * (A / z^15) + g.b n ^ 10 * (B / z^10) := by
            simp only [div_pow, div_div_eq_mul_div]
            ring
          _ ≤ _ := by
            rw [mul_add]
            exact add_le_add
              (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity))
              (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity))
      _ = ENNReal.ofReal ((∑' n, d n) * r) := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg (dn n) rn)
          (g.decay.mul_right r), tsum_mul_right]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right g.mass rn)
  refine ⟨fun z hz => ((est z hz).trans_lt ENNReal.ofReal_lt_top).ne, ?_⟩
  intro z hz
  rw [mul_div_assoc, mul_div_assoc, ← mul_add]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) (est z hz)

end GaussCircle.Sieve.Separation.Whitney
