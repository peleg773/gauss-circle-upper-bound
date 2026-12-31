module

public import GaussCircle.Dual.HighPoisson
public import GaussCircle.Dual.HighOuter

/-! Summing the interior and exterior errors of the Poisson formula.
Each endpoint contributes only a harmonic sum beyond the nearest modes. -/
set_option maxHeartbeats 1400000
@[expose] public noncomputable section
namespace GaussCircle.Dual.Pair.High
open Real Finset MonomialSpacing CommonPrime

variable {T ρ U r : ℝ} {H q i v : ℕ} {p : Row}

theorem Good.sum_cost (g : Good T ρ U r H q i)
    (hp : p ∈ rectangle (Z ρ U r) (U*r)) (hv : v ∈ frequencies q i) :
    (∑ n ∈ modes r i, cost T H p v (scaleW H r i) n) ≤
    200*(scaleW H r i + log (2+extent r i)) := by
  have c {x : ℝ} (hx : (H:ℝ) ≤ x) :=
    endpoint_sum g.extent_one g.one_le_scaleW (g.slope hp hv hx).1 (g.slope hp hv hx).2
  unfold cost modes rowSlope
  rw [sum_add_distrib]
  exact (add_le_add (c le_rfl) (c (by linarith only [g.hp] : (H:ℝ) ≤ 2*H))).trans_eq (by ring)

private theorem change_log (g : Good T ρ U r H q i) :
    scaleW H r i + log (2+extent r i) ≤
    (1+log (10^7))*(scaleW H r i + log (2+r*(2:ℝ)^i)) := by
  have rp := g.rp
  have ep : 0 < extent r i := zero_lt_one.trans_le g.extent_one
  have h := log_le_log (by positivity : 0 < 2+extent r i)
    (show 2+extent r i ≤ 10^7*(2+r*(2:ℝ)^i) by unfold extent; linarith)
  rw [log_mul (by norm_num) (by positivity)] at h
  have a : 0 ≤ log (10^7) := log_nonneg (by norm_num)
  have b : 0 ≤ log (2+r*(2:ℝ)^i) := log_nonneg (by linarith [show 0 < r*(2:ℝ)^i by positivity])
  linarith only [h,mul_le_mul_of_nonneg_left g.one_le_scaleW a,mul_nonneg a b]

theorem row_of_interior {B : ℝ} (bp : 0 < B)
    (inside : ∀ {T ρ U r : ℝ} {H q i : ℕ}, Good T ρ U r H q i →
      ∀ p ∈ rectangle (Z ρ U r) (U*r), ∀ v ∈ frequencies q i,
        ∀ n : ℤ, interiorMode T H p v n →
        ‖mode T H p v n - response T H p v n‖ ≤ B*cost T H p v (scaleW H r i) n) :
    RowTransform := by
  have lg : 0 ≤ log (10^7) := log_nonneg (by norm_num)
  refine ⟨(266+200*(B+900))*(1+log (10^7)),by positivity,?_⟩
  intro T ρ U r H q i g p hp v hv V
  let W := scaleW H r i
  let D := extent r i
  have err (n : ℤ) :
      ‖mode T H p v n - response T H p v n‖ ≤ (B+900)*cost T H p v W n := by
    have nn : 0 ≤ cost T H p v W n :=
      add_nonneg (endpoint_nonneg g.one_le_scaleW _) (endpoint_nonneg g.one_le_scaleW _)
    by_cases h : interiorMode T H p v n
    · exact (inside g p hp v hv n h).trans (mul_le_mul_of_nonneg_right (by linarith) nn)
    exact (g.outer_error hp hv n h).trans (mul_le_mul_of_nonneg_right (by linarith) nn)
  have sumerr : ‖(∑ n ∈ modes r i, mode T H p v n) - ∑ n ∈ modes r i, response T H p v n‖ ≤
      (B+900)*(200*(W+log (2+D))) := by
    rw [← sum_sub_distrib]
    apply (norm_sum_le_of_le _ (fun n _ => err n)).trans
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (g.sum_cost hp hv) (by positivity)
  rw [← g.responses hp hv]
  apply (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
  apply (add_le_add (g.poisson hp hv) sumerr).trans
  rw [mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_left (change_log g) (by positivity))
  have nn := log_nonneg (by linarith only [g.extent_one] : 1 ≤ 2+extent r i)
  unfold W D
  linarith only [nn,g.one_le_scaleW]

end GaussCircle.Dual.Pair.High
