module

public import GaussCircle.ArcClipComparison
public import GaussCircle.ArcClipReal

/-! The change of slope and the effect of moving an endpoint by one
integer are bounded uniformly on the positive vertical band. -/
set_option maxHeartbeats 1200000
@[expose] public noncomputable section
namespace GaussCircle.Arc.Third
open Real Finset

structure Scales (K L C t R u ω : ℝ) : Prop where
  kp : 0 < K
  lp : 0 < L
  hc : 2 ≤ C
  ht : 1 ≤ t
  rp : 0 < R
  lk : L ≤ R*K
  large : 256*C^3 ≤ K
  up : 0 < u
  lower : √K/(2*C*t^2) ≤ √u
  upper : √u ≤ C*√K/t^2
  small : |ω| ≤ 2*C^2

variable {K L C t R u ω v : ℝ} {J : Cuts} {r : ℤ × ℤ}

theorem slope_eq {x : ℝ} (xp : 0 < x) (ℓ u v ω : ℝ) :
    slope ℓ u v ω x = size ℓ u x * (1-ω/(2*x)) + ℓ*v := by
  rw [slope,size,pow_succ (√x) 2,sq_sqrt xp.le]
  field_simp

theorem flat_eq (ℓ u v x : ℝ) : flat ℓ u v x = size ℓ u x + ℓ*v := by
  rw [flat,size]; ring

namespace Scales

variable (g : Scales K L C t R u ω)
include g

theorem cp : 0 < C := by linarith only [g.hc]

theorem at_row {x : ℝ} (hx : x ∈ realRow K L C J r) :
    0 < x ∧ 0 < (r.2:ℝ) ∧ |ω| ≤ x/128 ∧
    L/(2*C^3*t^2) ≤ size r.2 u x ∧ size r.2 u x / x ≤ 2*C^4*R := by
  have cp := g.cp
  have xp := (div_pos g.kp cp).trans_le hx.1.1.1
  have hp := (div_pos g.lp cp).trans_le hx.1.2.1
  have h := (div_le_iff₀ cp).mp hx.1.1.1
  obtain ⟨a,b⟩ := physical_bounds g.kp g.lp g.ht g.hc hx.1.1.1 hx.1.1.2
    hx.1.2.1 hx.1.2.2 g.lower g.upper
  refine ⟨xp,hp,g.small.trans ?_,a,?_⟩
  · apply le_of_mul_le_mul_left _ cp
    linarith only [g.large,h]
  · rw [div_le_iff₀ xp]
    have e := g.lk.trans (mul_le_mul_of_nonneg_left h g.rp.le)
    linarith only [b,mul_le_mul_of_nonneg_left e (show 0 ≤ 2*C^3 by positivity)]

theorem compare (J : Cuts) (r : ℤ × ℤ) (v : ℝ) :
    Comparison (realRow K L C J r) (rowSet K L C J r) (reference K L C J r u v)
      (flat r.2 u v) (slope r.2 u v ω) (2*C^6*R) := by
  have cp := g.cp
  have rp := g.rp
  have up := g.up
  refine ⟨real_connected g.kp g.lp cp,real_lattice,reference_image g.kp g.lp cp up,
    ?_,by positivity,?_,?_⟩
  · intro x hx
    have xp := (g.at_row hx).1
    unfold flat
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := positivity)
  · intro x hx y hy h
    obtain ⟨xp,hp,_,_,b⟩ := g.at_row hx
    have yp := (g.at_row hy).1
    rw [flat_eq,flat_eq,add_sub_add_right_eq_sub]
    have a : 0 ≤ size r.2 u x := by unfold size; positivity
    by_cases le : x ≤ y
    · have eq (z : ℝ) (zp : 0 < z) : size r.2 u z*z = (r.2:ℝ)*√u*√z := by
        rw [size,div_mul_eq_mul_div,div_eq_iff (by positivity),mul_assoc _ (√z),mul_self_sqrt zp.le]
      have m : size r.2 u x*x ≤ size r.2 u y*y := by
        rw [eq x xp,eq y yp]
        gcongr
      have c : size r.2 u x-size r.2 u y ≤ size r.2 u x/x := by
        rw [le_div_iff₀ xp]
        have n : 0 ≤ size r.2 u y := by unfold size; positivity
        have d : size r.2 u y ≤ size r.2 u x :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (sqrt_le_sqrt le)
        linarith only [m,d,mul_le_mul_of_nonneg_left h n]
      exact c.trans (b.trans (by
        have := one_le_pow₀ (show 1 ≤ C by linarith only [g.hc]) (n:=2)
        linarith only [le_mul_of_one_le_right (show 0 ≤ 2*C^4*R by positivity) this]))
    · exact (sub_nonpos.mpr (show size r.2 u x ≤ size r.2 u y from
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (sqrt_le_sqrt (le_of_not_ge le)))).trans (by positivity)
  · intro x hx
    obtain ⟨xp,hp,_,_,b⟩ := g.at_row hx
    have hn : 0 ≤ size r.2 u x/x := by unfold size; positivity
    rw [slope_eq xp,flat_eq,show size r.2 u x*(1-ω/(2*x))+(r.2:ℝ)*v -
      (size r.2 u x+(r.2:ℝ)*v) = -(size r.2 u x/x * ω/2) by ring,
      abs_neg,abs_div,abs_mul,abs_of_nonneg hn,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact (div_le_div_of_nonneg_right (mul_le_mul b g.small (abs_nonneg _) (by positivity))
      (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

end Scales
end GaussCircle.Arc.Third
