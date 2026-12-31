module

public import GaussCircle.ArcSymbolOrder

/-! Expand the residual phase by the exponential series. The real
argument is a product of four bounded monotone factors. -/
set_option maxHeartbeats 1400000
@[expose] public noncomputable section
namespace GaussCircle.Arc.Third
open Real Finset Horizontal Coordinate CommonPrime

def residual (v u ω : ℝ) (p : Site) :=
  let d := offset v p
  let z := zCoord v u ω p
  (p.2:ℝ)*ω^2*d^3/u * ((2*z-1)/(4*z^4))

namespace Scales
variable {K L C t R u ω : ℝ} (g : Scales K L C t R u ω)
include g

theorem residual_multiplier (v : ℝ) :
    Multiplier (dualSites K L C full u v) v (fun p => (residual v u ω p:ℂ)) (8*C^8*R) := by
  let S := dualSites K L C full u v
  have cp := g.cp
  have lp := g.lp
  have kp := g.kp
  have up := g.up
  have tp := zero_lt_one.trans_le g.ht
  have h₁ : Multiplier S v (fun p => (((p.2:ℝ)*ω^2:ℝ):ℂ)) (4*C^5*L) := by
    refine radial_coord.mono _ (by positivity) (fun p hp => ?_) (fun p _ q _ e =>
      mul_le_mul_of_nonneg_right e (sq_nonneg ω))
    have hp' := g.radial_pos hp
    refine ⟨by positivity,?_⟩
    exact (mul_le_mul (g.range hp).1.2 (show ω^2 ≤ (2*C^2)^2 by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) g.small 2)
      (sq_nonneg _) (by positivity)).trans_eq (by ring)
  have h₂ : Multiplier S v (fun p => ((offset v p / xCoord v u p : ℝ):ℂ)) (C^3/K) := by
    refine angle_coord.mono _ (by positivity) (fun p hp => ?_) (fun p hp q hq e => ?_)
    · have dp := g.dp hp
      have xp := g.xp hp
      have du : offset v p ≤ C^2 := (g.range hp).2.2.1.2.trans
        (div_le_self (sq_nonneg C) (one_le_pow₀ g.ht))
      refine ⟨by positivity,?_⟩
      exact (div_le_div₀ (by positivity) du (by positivity) (g.range hp).2.1.1).trans_eq (by field_simp)
    · obtain ⟨a,b⟩ := g.ordered hp hq e
      exact div_le_div₀ (g.dp hq).le a (g.xp hq) b
  obtain ⟨f,hf,hm⟩ := g.z_order v
  let z := zCoord v u ω
  have h₃ : Multiplier S v (fun p => ((2*z p-1:ℝ):ℂ)) 2 := by
    refine hf.mono _ (by norm_num) (fun p hp => ?_) (fun p hp q hq e => ?_)
    · obtain ⟨a,b⟩ := g.z_bounds hp
      unfold z
      constructor <;> linarith only [a,b]
    · exact sub_le_sub (mul_le_mul_of_nonneg_left (hm p hp q hq e) (by norm_num)) le_rfl
  have h₄ : Multiplier S v (fun p => ((1/(4*z p^4):ℝ):ℂ)) 1 := by
    refine hf.anti _ zero_le_one (fun p hp => ?_) (fun p hp q hq e => ?_)
    · have a : 7/8 ≤ z p := (g.z_bounds hp).1
      have b : 1 ≤ 4*z p^4 := by linarith only [pow_le_pow_left₀ (by norm_num) a 4]
      exact ⟨by positivity, (div_le_one (zero_lt_one.trans_le b)).mpr b⟩
    · have a : 0 < z p := lt_of_lt_of_le (by norm_num) (g.z_bounds hp).1
      exact div_le_div_of_nonneg_left zero_le_one (by positivity)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ a.le (hm p hp q hq e) _) (by norm_num))
  have bd : 4*C^5*L*(C^3/K)*2*1 ≤ 8*C^8*R := by
    calc
      _ = 8*C^8*(L/K) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ((div_le_iff₀ kp).mpr g.lk) (by positivity)
  have h : Multiplier S v (fun p => (residual v u ω p:ℂ)) (4*C^5*L*(C^3/K)*2*1) := by
    refine (((h₁.mul h₂).mul h₃).mul h₄).congr (fun p hp => ?_)
    have dp := g.dp hp
    simp only [residual,z,← Complex.ofReal_mul,xCoord,kZero]
    congr 1
    rw [show offset v p/(u/offset v p^2) = offset v p^3/u by field_simp]
    ring
  refine ⟨h.nn.trans bd,fun y M mp hy J => ?_⟩
  exact (h.apply y M mp hy J).trans (mul_le_mul_of_nonneg_right bd mp)

end Scales
end GaussCircle.Arc.Third
