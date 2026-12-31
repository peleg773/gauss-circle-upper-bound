module

public import GaussCircle.ArcRow
public import GaussCircle.ArcQuadraticModel

/-! The Fresnel tails have the curvature scale close to an endpoint
and decay with the inverse frequency gap away from that endpoint. -/
set_option maxHeartbeats 1300000
@[expose] public noncomputable section
namespace GaussCircle.Arc.Third
open Real Dual.Pair.High Quadratic

theorem tail_le {B X D y r W : ℝ} (bp : 1 ≤ B) (xp : 0 < X) (dp : 0 < D)
    (hw : √(X/D) ≤ 3*W) (h : |r| ≤ 2*B*D*|y|) :
    X*tail (D*X) y ≤ 9*B*endpoint W r := by
  have bp' := zero_lt_one.trans_le bp
  have hp : 0 < √(D*X) := sqrt_pos.mpr (by positivity)
  have he : X*tail (D*X) y = 3*X/(√(D*X) + D*X*|y|) := by
    rw [tail,show √(D*X) + D*X*|y| = √(D*X)*(1+√(D*X)*|y|) by
      rw [mul_add,mul_one,← mul_assoc,Real.mul_self_sqrt (by positivity)]]
    field_simp
  rw [he,endpoint]
  split
  · have eq : X/√(D*X) = √(X/D) := by
      rw [← Real.sqrt_sq xp.le, ← Real.sqrt_div (sq_nonneg _)]
      congr 1
      rw [Real.sqrt_sq xp.le]
      field_simp
    calc
      _ ≤ 3*X/√(D*X) := div_le_div_of_nonneg_left (by positivity) hp
        (le_add_of_nonneg_right (by positivity))
      _ = 3*√(X/D) := by rw [mul_div_assoc,eq]
      _ ≤ 3*(3*W) := by gcongr
      _ ≤ _ := by
        have wp : 0 ≤ W := by linarith only [hw,Real.sqrt_nonneg (X/D)]
        linarith only [mul_le_mul_of_nonneg_right bp wp]
  · rename_i hr
    rw [mul_one_div,div_le_div_iff₀ (by positivity) (zero_lt_one.trans (not_le.mp hr))]
    linarith only [mul_le_mul_of_nonneg_left h xp.le, mul_pos bp' hp,
      show 0 ≤ B*D*X*|y| by positivity]

theorem correction_le {D V W r : ℝ} (dp : 0 < D) (vp : 0 < V)
    (lo : V/4 ≤ D) (hw : 1 ≤ W) (h : |r| ≤ 2*V) :
    4/D ≤ 32*(1+1/V)*endpoint W r := by
  rw [endpoint]
  split
  · refine le_trans ?_ (le_mul_of_one_le_right (by positivity) hw)
    rw [mul_add,mul_one,mul_one_div]
    exact (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 4) (by positivity) lo).trans
      (by rw [div_div_eq_mul_div]; field_simp; linarith)
  · rename_i hr
    rw [mul_one_div,div_le_div_iff₀ dp (zero_lt_one.trans (not_le.mp hr))]
    have h' : 32*D ≤ 32*(1+1/V)*D :=
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by norm_num)
        (le_add_of_nonneg_right (by positivity))) dp.le
    linarith only [h,lo,h']

theorem width_le {X a V D : ℝ} (vp : 0 < V) (xp : 0 < X) (hi : X ≤ 2*a)
    (lo : V/4 ≤ D) : √(X/D) ≤ 3*(1+√(a/V)) := by
  have ap : 0 < a := by linarith
  have dp : 0 < D := by linarith
  have h : X/D ≤ 9*(a/V) := by
    rw [← mul_div_assoc,div_le_div_iff₀ dp vp]
    linarith only [mul_le_mul_of_nonneg_left lo ap.le,mul_le_mul_of_nonneg_right hi vp.le,
      mul_pos vp ap]
  apply (sqrt_le_sqrt h).trans
  rw [sqrt_mul (by norm_num),show √9 = 3 by rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num]
  linarith

end GaussCircle.Arc.Third
