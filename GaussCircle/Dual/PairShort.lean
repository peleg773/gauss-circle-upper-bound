module

public import GaussCircle.Dual.PairBandSecond

/-! Sum the first term of the second derivative estimate up to V³ r = H.
Beyond this point the same term is still harmless if V r ≤ 1. -/
set_option maxHeartbeats 1000000
@[expose] public noncomputable section
namespace GaussCircle.Dual.Pair
open Real Finset

variable {r V : ℝ} {H : ℕ}

def shortExtra (r : ℝ) (H i : ℕ) : ℝ :=
  let V := (2:ℝ)^i
  if V^3*r ≤ H then V*√(V*r/H) else 0

theorem shortExtra_nonneg (r : ℝ) (H i : ℕ) : 0 ≤ shortExtra r H i := by
  unfold shortExtra
  dsimp only
  split <;> positivity

theorem shortExtra_sum (rp : 0 < r) (hp : 0 < (H:ℝ)) (I : Finset ℕ) :
    (∑ i ∈ I, shortExtra r H i) ≤ 2 := by
  let S := I.filter (fun i => ((2:ℝ)^i)^3*r ≤ H)
  have eq : (∑ i ∈ I, shortExtra r H i) =
      ∑ i ∈ S, (2:ℝ)^i*√((2:ℝ)^i*r/H) := by
    unfold S
    rw [sum_filter]
    rfl
  rw [eq]
  rcases S.eq_empty_or_nonempty with h | h
  · rw [h,sum_empty]; norm_num
  let m := S.max' h
  let M := (2:ℝ)^m
  have mp : 0 < M := by unfold M; positivity
  have cap : M^3*r ≤ H := (mem_filter.mp (S.max'_mem h)).2
  have price : M*√(M*r/H) ≤ 1 := by
    have sq : (M*√(M*r/H))^2 ≤ 1 := by
      rw [mul_pow,sq_sqrt (by positivity),← mul_div_assoc,div_le_iff₀ hp]
      linarith only [cap]
    nlinarith only [sq]
  have sub : S ⊆ range (m+1) := fun i hi =>
    mem_range.mpr (Nat.lt_succ_of_le (le_max' _ _ hi))
  calc
    _ ≤ ∑ i ∈ S, (2:ℝ)^i*√(M*r/H) := by
      apply sum_le_sum
      intro i hi
      have l : i ≤ m := le_max' _ _ hi
      unfold M
      gcongr
      norm_num
    _ = (∑ i ∈ S, (2:ℝ)^i)*√(M*r/H) := by rw [sum_mul]
    _ ≤ 2*M*√(M*r/H) := by
      apply mul_le_mul_of_nonneg_right _ (sqrt_nonneg _)
      exact (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)).trans
        (sum_dyadic_powers m).1
    _ ≤ 2 := by linarith only [price]

theorem unit_slope (rp : 0 < r) (hp : 0 < (H:ℝ)) (vp : 0 < V) (sm : V*r ≤ 1) :
    V*√(V*r/H) ≤ √V/√(H*r) := by
  have sq : (V*√(V*r/H))^2 ≤ (√V/√(H*r))^2 := by
    rw [mul_pow,div_pow,sq_sqrt (by positivity),sq_sqrt vp.le,sq_sqrt (by positivity)]
    field_simp
    nlinarith only [pow_le_pow_left₀ (mul_pos vp rp).le sm 2]
  exact le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by positivity) sq

end GaussCircle.Dual.Pair
