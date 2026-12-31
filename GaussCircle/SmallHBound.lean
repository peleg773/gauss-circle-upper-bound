module

public import GaussCircle.Outside

/-! The exponent pair (2/7, 4/7) in the application on p. 24.
Central windows and nonstationary tails cover every integer in the clip. -/
@[expose] public noncomputable section
namespace GaussCircle.SmallH
open VanDerCorput Finset

variable {T : ℝ} {b : Block T}

theorem Middle.reciprocal {X c : ℝ} (d : Middle b X c) (a : ℝ) :
    ‖∑ i ∈ b.indices, e (X/(4*i+c)+a)‖ ≤
      210040000 * budget b + 49 * ‖dualSum b X c‖ := by
  simp only [e_add,← sum_mul,norm_mul,norm_e,mul_one]
  rw [← sum_sdiff (core_subset b X c)]
  exact (norm_add_le _ _).trans ((add_le_add d.outside_bound d.core_bound).trans_eq (by ring))

/-- For widths below the threshold of quadrature use the second
derivative test, expressed in terms of the dual length. -/
theorem narrow (b : Block T) (ht : 4 ≤ T) (hw : width b ≤ 65536) :
    b.S ≤ 52428800000 * T^(b.p-b.m) := by
  have ht' : 0 < T := by linarith
  have he : T^(b.p/2) = width b * T^(b.p-b.m) := by
    unfold width
    rw [← Real.rpow_add ht']
    congr 1
    ring
  have hs := block_second b ht
  rw [he] at hs
  linarith only [hs,mul_le_mul_of_nonneg_right hw (by positivity : 0 ≤ T^(b.p-b.m))]

theorem full_pair (b : Block T) (ht : 4 ≤ T) :
    b.S ≤ 100000000000 * T^(2*(1+h b.p b.m)/7) := by
  have ht' : 0 < T := by linarith
  have hbase : 1 ≤ T := by linarith
  rw [show 1+h b.p b.m = b.p+b.m by unfold h; ring]
  by_cases h₁ : 4*b.m ≤ 3*b.p
  · by_cases h₂ : 5*b.p ≤ 9*b.m
    · by_cases hw : 65536 ≤ width b
      · let P := T^(2*(b.p+b.m)/7)
        have hp : 0 < P := by unfold P; positivity
        have hb : budget b ≤ P := budget_le hbase _ (by linarith) (by linarith)
        have hs : b.S ≤ 2*(216400000*P) := by
          apply block_of_reciprocal b ht (by positivity)
          intro X c a hx hX hc
          have d : Middle b X c := ⟨ht,by linarith,by linarith,hx,hX,hc,hw⟩
          have h := dualSum_bound b ht h₁ h₂ hx hX hc
          rw [show 1+GaussCircle.h b.p b.m = b.p+b.m by unfold GaussCircle.h; ring] at h
          change ‖dualSum b X c‖ ≤ 128000 * P at h
          exact (d.reciprocal a).trans (by linarith)
        change b.S ≤ 100000000000*P
        linarith
      · exact (narrow b ht (le_of_not_ge hw)).trans (mul_le_mul (by norm_num)
          (Real.rpow_le_rpow_of_exponent_le hbase (by linarith)) (by positivity) (by norm_num))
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
