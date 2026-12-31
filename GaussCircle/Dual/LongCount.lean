module

public import GaussCircle.Dual.LongDyad
public import GaussCircle.Dual.LongTransfer

/-! Unconditional arithmetic estimate for the adjusted shift length. -/
set_option maxHeartbeats 1500000
@[expose] public noncomputable section
namespace GaussCircle.Dual.Longer
open Pair Finset

/-- The three tests in the dual arithmetic pair count, including
both windings and every real shift. This uses no spacing hypothesis. -/
theorem arithmetic_pairs : FifthPairs := by
  classical
  intro η he
  let δ := η/2
  have d : 0 < δ := half_pos he
  obtain ⟨K,L,kp,lp,estimate⟩ := dyads (half_pos d)
  obtain ⟨C,cp,hz⟩ := zero_count he
  have logp := logCost_pos d
  let L' := max L largeCutoff
  let D := max (9*L') (C+3*logCost δ*K)
  have dp : 0 < D := lt_of_lt_of_le (by positivity) (le_max_right ..)
  refine ⟨D,dp,?_⟩
  intro T ht b H hh lo hi ml ω
  let J := longLength T b.p b.m
  let U := T^(b.p-b.m)
  have ht' : 1 ≤ T := by linarith
  have mh := (b.parameters ht).1
  have hu : 1 ≤ U := Real.one_le_rpow ht' (by linarith)
  have R := of_block b ht hh
  have tp := R.t
  have up : 0 < U := R.u
  have height := block_height b ht hh
  have S : Scales T (T^b.p) U J H := scales ht' height lo hi ml mh
  have hp := S.hp
  rw [Real.rpow_add tp (2*b.p-1),← mass tp height,← mul_assoc]
  by_cases small : T ≤ L'
  · apply (trivial_count ht' he.le hu S.size small).trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left ..)
      (mul_pos hp up).le) (by positivity)
  have hl := (le_max_left L largeCutoff).trans (le_of_not_ge small)
  have help := thin ht' lo mh ((le_max_right L largeCutoff).trans_lt (lt_of_not_ge small))
  have bound (i) (_ : i ∈ displacementDyads U) :
      ((dyad J H T U 0 ((2:ℝ)^i)).card:ℝ) ≤ K*(H*U)*T^δ*3 := by
    have h := estimate T ht hl b H hh lo hi ml ((2:ℝ)^i) (zpow_pos (by norm_num) _)
    rw [add_halves] at h
    exact h.trans (le_mul_of_one_le_right (by positivity) (by norm_num))
  have nz := dyad_sum d kp R S hu help bound
  rw [show δ+δ=η by unfold δ; ring] at nz
  rw [pairs_omega,Pair.split,Nat.cast_add]
  apply (add_le_add (hz ht' hu R S) nz).trans
  rw [← add_mul,← add_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right ..)
    (mul_pos hp up).le) (by positivity)

end GaussCircle.Dual.Longer
