module

public import GaussCircle.ArcClipWeight

/-! The endpoint replacement on page 24 for the entire maximal prefix.
The reference sum still uses the exact saddle in its phase and amplitude. -/
set_option maxHeartbeats 1400000
@[expose] public noncomputable section
namespace GaussCircle.Arc.Third
open Real Finset

def referenceSum (K L C : ℝ) (J : Cuts) (v α u ω : ℝ) :=
  ∑ r ∈ labels L C, ∑ q ∈ reference K L C J r u v, response r.2 α u v ω q

def endpointCost (C R : ℝ) := C^3*(4*(2*(2*C^6*R)+1)*(16*C^2))

variable {K L C t R u ω : ℝ}

theorem exact_sum (ℓ α u v ω : ℝ) (S : Finset ℤ) :
    clipped ℓ α u v ω S = ∑ q ∈ seen S (slope ℓ u v ω), response ℓ α u v ω q := by
  by_cases h : S.Nonempty
  · rw [clipped,seen,dite_eq_left h,dite_eq_left h,dual]
  · rw [clipped,seen,dite_eq_right h,dite_eq_right h,sum_empty]

theorem Scales.endpoints (g : Scales K L C t R u ω) (J : Cuts) (v α : ℝ) :
    ‖transformed K L C J v α u ω - referenceSum K L C J v α u ω‖ / √(K*L)
      ≤ endpointCost C R * t := by
  have cp := g.cp
  have kp := g.kp
  have lp := g.lp
  have rp := g.rp
  have tp := zero_lt_one.trans_le g.ht
  unfold transformed referenceSum
  simp_rw [exact_sum]
  rw [← sum_sub_distrib,div_le_iff₀ (by positivity)]
  let B := 4*(2*(2*C^6*R)+1)*(16*C^2*(t*√(K/L)))
  have b (r : ℤ × ℤ) :
      ‖(∑ q ∈ seen (rowSet K L C J r) (slope r.2 u v ω), response r.2 α u v ω q) -
        ∑ q ∈ reference K L C J r u v, response r.2 α u v ω q‖ ≤ B :=
    (g.compare J r v).bound _ (by positivity) (fun _ h => g.weight α h)
  apply (norm_sum_le_of_le (labels L C) (fun r _ => b r)).trans
  rw [sum_const,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right (labels_card lp cp) (by unfold B; positivity)).trans_eq
  have h : L*√(K/L) = √(K*L) := by
    rw [sqrt_div kp.le,sqrt_mul kp.le,← mul_div_assoc,div_eq_iff (by positivity),
      mul_assoc (√K),mul_self_sqrt lp.le,mul_comm]
  rw [← h]
  unfold B endpointCost
  ring

theorem scales_of_physical (kp : 0 < K) (lp : 0 < L) (hc : 2 ≤ C) (ht : 1 ≤ t)
    (rp : 0 < R) (lk : L ≤ R*K) (hk : 256*C^3 ≤ K) (up : 0 < u)
    (ho : |ω| ≤ 2*C^2) {x : Point} (hx : x ∈ window K t C)
    (eq : x = physical (x 0) (x 1) u ω) : Scales K L C t R u ω := by
  have cp : 0 < C := by linarith
  have he : x 2 = 2*√u := congrFun eq 2
  have lo : height K t/C ≤ x 2 := hx.1 2
  have hi : x 2 ≤ C*height K t := hx.2 2
  have hh : height K t = √K/t^2 := by rw [height,zpow_neg,zpow_ofNat,div_eq_inv_mul]
  rw [he,hh] at lo hi
  refine ⟨kp,lp,hc,ht,rp,lk,hk,up,?_,?_,ho⟩
  · rw [show √K/(2*C*t^2) = √K/t^2/C/2 by ring]
    linarith only [lo]
  · rw [mul_div_assoc]
    linarith only [hi,sqrt_nonneg u]

end GaussCircle.Arc.Third
