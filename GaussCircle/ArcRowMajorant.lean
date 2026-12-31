module

public import GaussCircle.ArcRowPrefix
public import GaussCircle.ArcUnweighted

/-! The remaining patch comparison can be stated using a majorant for
the dual rows alone. The inverse transform and the original masked sums
are absent from this condition. -/
set_option maxHeartbeats 1300000
@[expose] public noncomputable section
namespace GaussCircle.Arc.Third
open Real Finset MeasureTheory VanDerCorput

def Majorant (K L t C R : ℝ) : Prop :=
  ∃ G : Point → ℝ, (∀ x ∈ window K t C, 0 ≤ G x) ∧
    IntegrableOn (fun x => G x ^ (10:ℕ)) (window K t C) ∧
    (∫ x in window K t C, G x ^ (10:ℕ)) ≤ volume.real (window K t C)*R^10 ∧
    ∀ x ∈ window K t C, ∀ u ω : ℝ, 0 < u → x = physical (x 0) (x 1) u ω →
      |ω| ≤ 2*C^2 → ∀ J : Cuts, ‖transformed K L C J (x 0) (x 1) u ω‖ / √(K*L) ≤ G x

private theorem count {C x : ℝ} (cp : 0 < C) (xp : 0 < x) :
    ((Icc ⌈x/C⌉ ⌊C*x⌋).card:ℝ) ≤ C*x := by
  have hh : (1:ℤ) ≤ ⌈x/C⌉ := by
    have h : (0:ℤ) < ⌈x/C⌉ := Int.lt_ceil.mpr (by simpa using div_pos xp cp)
    omega
  have hp := Int.floor_nonneg.mpr (mul_pos cp xp).le
  refine (Nat.cast_le.mpr (card_le_card (Icc_subset_Icc hh (le_refl ⌊C*x⌋)))).trans ?_
  rw [Int.card_Icc,add_sub_cancel_right,← Int.cast_natCast,Int.toNat_of_nonneg hp]
  exact Int.floor_le _

theorem bounded_peak {K L c C : ℝ} (kp : 0 < K) (lp : 0 < L) (cp : 0 < c)
    (hp : 0 < C) (small : K ≤ 256*C^3) (hl : L ≤ c^2*K) (x : Point) :
    peak K L C 0 x / √(K*L) ≤ 256*C^5*c := by
  classical
  obtain ⟨J,h⟩ := peak_attained K L C 0 x
  have hn : peak K L C 0 x ≤ C^2*(K*L) := by
    rw [h,prefixSum]
    apply (norm_sum_le _ _).trans
    simp only [coeff_zero,Complex.ofReal_one,one_mul,norm_e,sum_const,nsmul_eq_mul,mul_one]
    have sub : support K L C J ⊆ rectangle K L C := filter_subset _ _
    apply (Nat.cast_le.mpr (card_le_card sub)).trans
    rw [rectangle,card_product,Nat.cast_mul]
    exact (mul_le_mul (count hp kp) (count hp lp) (by positivity) (by positivity)).trans_eq (by ring)
  have he : √(K*L) ≤ c*K := by
    apply sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    linarith only [mul_le_mul_of_nonneg_left hl kp.le]
  apply (div_le_div_of_nonneg_right hn (sqrt_nonneg _)).trans
  calc
    _ = C^2*√(K*L) := by
      rw [div_eq_iff (by positivity),mul_assoc,Real.mul_self_sqrt (by positivity)]
    _ ≤ C^2*(c*(256*C^3)) := mul_le_mul_of_nonneg_left (he.trans
      (mul_le_mul_of_nonneg_left small cp.le)) (sq_nonneg _)
    _ = _ := by ring

end GaussCircle.Arc.Third
