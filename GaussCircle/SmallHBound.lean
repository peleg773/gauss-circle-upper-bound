module

public import GaussCircle.Outside

/-! The exponent pair (2/7, 4/7) in the application on p. 24.
Central windows and nonstationary tails cover every integer in the clip. -/
@[expose] public noncomputable section
namespace GaussCircle.SmallH
open VanDerCorput Finset

variable {T : ℝ} {b : Block T}

theorem Middle.reciprocal {X c : ℝ} (d : Middle b X c) (a : ℝ) :
    ‖∑ i ∈ b.indices, e (X/(4*i+c)+a)‖ ≤ 216400000 * budget b := by
  simp only [e_add,← sum_mul,norm_mul,norm_e,mul_one]
  rw [← sum_sdiff (core_subset b X c)]
  exact (norm_add_le _ _).trans ((add_le_add d.outside_bound d.core_bound).trans_eq (by ring))

theorem budget_eq (b : Block T) (ht : 4 ≤ T) :
    T^(b.p/2) = window T b.p b.m * budget b := by
  unfold window budget
  rw [← Real.rpow_add (by linarith : 0 < T)]
  congr 1
  ring

theorem full_pair (b : Block T) (ht : 4 ≤ T) :
    b.S ≤ 100000000000 * T^(2*(1+h b.p b.m)/7) := by
  have ht' : 0 < T := by linarith
  have hbase : 1 ≤ T := by linarith
  rw [show 1+h b.p b.m = b.p+b.m by unfold h; ring]
  have hb : 0 < budget b := by unfold budget; positivity
  by_cases h₁ : 4*b.m ≤ 3*b.p
  · by_cases h₂ : 5*b.p ≤ 9*b.m
    · by_cases hw : 65536 ≤ width b
      · have hs : b.S ≤ 2*(216400000*budget b) := by
          apply block_of_reciprocal b ht (by positivity)
          intro X c a hx hX hc
          exact (show Middle b X c from ⟨ht,h₁,h₂,hx,hX,hc,hw⟩).reciprocal a
        change b.S ≤ 100000000000*budget b
        linarith
      · have hv : window T b.p b.m ≤ width b :=
          Real.rpow_le_rpow_of_exponent_le hbase (by linarith)
        have hs := block_second b ht
        rw [budget_eq b ht] at hs
        change b.S ≤ 100000000000*budget b
        linarith only [hs,mul_le_mul_of_nonneg_right (hv.trans (le_of_not_ge hw)) hb.le,hb]
    · exact (block_third b ht).trans (mul_le_mul (by norm_num)
        (Real.rpow_le_rpow_of_exponent_le hbase (by linarith)) (by positivity) (by norm_num))
  · exact (block_second b ht).trans (mul_le_mul (by norm_num)
      (Real.rpow_le_rpow_of_exponent_le hbase (by linarith)) (by positivity) (by norm_num))

/-- First case of §7.2, including equality, without an epsilon loss. -/
theorem small_h (b : Block T) (ht : 4 ≤ T) (hs : h b.p b.m ≤ 1/12) :
    b.S ≤ 100000000000 * T^θ :=
  (full_pair b ht).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by linarith) (by unfold θ; linarith)) (by norm_num))

end GaussCircle.SmallH
