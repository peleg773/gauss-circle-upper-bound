module

public import GaussCircle.Dual.SharpClip
public import GaussCircle.Dual.SharpWeight
public import GaussCircle.Dual.Poisson.Shifted

/-! Application of the shifted formula on pages 24 and 27. The
curvature term and the logarithm of the dual length are additive. -/
set_option maxHeartbeats 1000000
@[expose] public noncomputable section
namespace GaussCircle.Dual.Sharp
open Finset VanDerCorput SmallH

variable {T : ℝ} (b : Block T)

def cost := T^(b.m-b.p/2) + Real.log (2+T^(b.p-b.m))

theorem log_lower (ht : 4 ≤ T) : 1/2 ≤ Real.log (2+T^(b.p-b.m)) := by
  have hp : 0 < T := by linarith
  have h := Real.log_le_sub_one_of_pos (show 0 < (2:ℝ)⁻¹ by norm_num)
  rw [Real.log_inv] at h
  exact le_trans (by linarith only [h]) (Real.log_le_log (by norm_num : (0:ℝ) < 2)
    (le_add_of_nonneg_right (by positivity)))

theorem cost_pos (ht : 4 ≤ T) : 0 < cost b := by
  have hp : 0 < T := by linarith
  exact add_pos (by positivity) (lt_of_lt_of_le (by norm_num) (log_lower b ht))

theorem one_le_length (ht : 4 ≤ T) : 1 ≤ T^(b.p-b.m) := by
  obtain ⟨hm,_,hh⟩ := b.parameters ht
  unfold h at hh
  exact Real.one_le_rpow (by linarith) (by linarith)

/-- A single harmonic. Both ends of the dual interval are included
even when the corresponding stationary point is an endpoint. -/
theorem single {X c : ℝ} {a d : ℤ} (ht : 4 ≤ T) (had : a ≤ d)
    (hg : b.interval = Set.Icc (a:ℝ) (d:ℝ)) (hx : b.H*T ≤ X) (hX : X ≤ 2*(b.H*T))
    (hc : |c| ≤ 1) (z : ℝ) :
    ‖∑ i ∈ Icc a d, e (X/(4*i+c)+z)‖ ≤ 40800 * cost b + ‖dualSum b X c‖ := by
  have tp : 0 < T := by linarith
  have hp : 0 < b.H*T := mul_pos (by linarith [b.Hge]) tp
  have xp := hp.trans_le hx
  have hab : (a:ℝ) ≤ d := by exact_mod_cast had
  have l := (b.inside (show (a:ℝ) ∈ b.interval by rw [hg]; exact ⟨le_rfl,hab⟩)).1
  have u := (b.inside (show (d:ℝ) ∈ b.interval by rw [hg]; exact ⟨hab,le_rfl⟩)).2
  have hm := M_ge b ht
  have ha : 3*b.M/4 ≤ (a:ℝ)+c/4 := by linarith [(abs_le.mp hc).1]
  have hd : (d:ℝ)+c/4 ≤ 9*b.M/4 := by linarith [(abs_le.mp hc).2]
  have ha' : 0 < (a:ℝ)+c/4 := by linarith
  have hd' : 0 < (d:ℝ)+c/4 := by linarith
  have hm' := b.Mpos
  have hU : (X/4)/((a:ℝ)+c/4)^2 ≤ T^(b.p-b.m) := by
    change _ ≤ dualLength T b.p b.m
    rw [dualLength_eq b ht,div_le_div_iff₀ (by positivity) (by positivity)]
    have he := pow_le_pow_left₀ (by positivity) ha 2
    linarith only [mul_le_mul_of_nonneg_left he hp.le,
      mul_le_mul_of_nonneg_right hX (sq_nonneg b.M),mul_nonneg hp.le (sq_nonneg b.M)]
  have hw : 1 ≤ 1+8*T^(b.m-b.p/2) := le_add_of_nonneg_right (by positivity)
  have he := Poisson.shifted had ha' (by linarith only [ha,hd]) (by positivity : 0 < X/4) hw
    ((scale b ht hx hd' hd).trans (le_add_of_nonneg_left zero_le_one)) (one_le_length b ht) hU
  rw [← frequencies_eq b ht had hg hx hX hc] at he
  have id (i : ℤ) : X/(4*i+c) = (X/4)/((i:ℝ)+c/4) := by
    rw [div_div,show 4*((i:ℝ)+c/4) = 4*i+c by ring]
  simp only [e_add,← sum_mul,norm_mul,norm_e,mul_one,id]
  have ht' := norm_le_norm_sub_add _ _ |>.trans (add_le_add he le_rfl)
  rw [main_norm b c xp] at ht'
  refine ht'.trans (add_le_add ?_ le_rfl)
  unfold cost
  linarith only [log_lower b ht]

end GaussCircle.Dual.Sharp
