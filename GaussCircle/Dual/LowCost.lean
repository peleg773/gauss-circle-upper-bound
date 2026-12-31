module

public import GaussCircle.Dual.LowScales

/-! Both terms from Wang's discrete sieve at half-period width.
The loss in the pair count is allowed even when 5m−4p is positive. -/
set_option maxHeartbeats 1400000
@[expose] public noncomputable section
namespace GaussCircle.Dual.Low
open Real

def factor : ℝ := (deltaCost*(1/4)*ratioCost)^(1/30:ℝ) + (deltaCost*ratioCost)^(1/20:ℝ)
def total (C ε : ℝ) := 2*(1*3) + (1+2*π*(100^7*3^7)) * ((2*C)*(3^ε*(3*factor)))

variable {T p m L C ε : ℝ} {H : ℕ}

theorem terms (ht : 1 ≤ T) (lo : 13/21 ≤ p) (hi : p ≤ 0.6255) (mh : m ≤ 1/2)
    (hh : (H:ℝ) = T^(h p m)) (hal : T^(2*p-1)/2 ≤ L) :
    Size T (Wang.terms (1/4) (1+(length T p m:ℝ)^6 * D' T p m)
      (budget T p m L H) L) factor (θ-p/2) := by
  have tp : 0 < T := by linarith
  have hr := ratio ht lo mh hh hal
  have hd := sixth ht lo mh
  have q : Size T (1/4) (1/4) 0 := ⟨by norm_num, by norm_num, by simp⟩
  have a := ((hd.mul q tp).mul hr tp).pow tp (by norm_num : (0:ℝ) ≤ 1/30)
  have b := (hd.mul hr tp).pow tp (by norm_num : (0:ℝ) ≤ 1/20)
  refine (a.weaken ht ?_).add (b.weaken ht ?_)
  all_goals
    unfold θ d₅
    rcases le_total 0 (5*m-4*p) with hm|hm
    · rw [max_eq_right hm]; linarith
    · rw [max_eq_left hm]; linarith

theorem price (ht : 1 ≤ T) (lo : 13/21 ≤ p) (hi : p ≤ 0.6255) (mh : m ≤ 1/2)
    (ml : 1/12 ≤ h p m) (hh : (H:ℝ) = T^(h p m)) (hal : T^(2*p-1)/2 ≤ L)
    (hl : L ≤ 3*T^(2*p-1)) (hc : 0 < C) (he : 0 < ε) :
    let J := length T p m
    T^(m-h p m-p/2) *
      (2*H*J + (1+2*π*(100^7*3^7)) * (2*C*(J:ℝ)^ε*J*L*
        Wang.terms (1/4) (1+(J:ℝ)^6 * D' T p m) (budget T p m L H) L)/J) ≤
      total C ε * T^(θ+ε) := by
  intro J
  have tp : 0 < T := by linarith
  have jp : 0 < (J:ℝ) := lt_of_lt_of_le (by positivity) (bounds ht lo mh).2.1
  have hj : Size T (J:ℝ) 3 (power p m) := ⟨jp.le, by norm_num, (bounds ht lo mh).2.2⟩
  have hH : Size T (H:ℝ) 1 (h p m) := ⟨by positivity, by norm_num, by rw [one_mul,hh]⟩
  have hL : Size T L 3 (2*p-1) := ⟨le_trans (by positivity) hal,by norm_num,hl⟩
  have endpts := (hH.mul hj tp).apply_constant (by norm_num : (0:ℝ) < 2)
  have hv := (hj.weaken ht (show power p m ≤ 1 by unfold h at ml; unfold power; linarith)).pow tp he.le
  have hmain := (((hv.mul (hL.mul (terms ht lo hi mh hh hal) tp) tp).apply_constant
    (by positivity : 0 < 2*C)).apply_constant (by positivity : 0 < 1+2*π*(100^7*3^7)))
  have cancel (z : ℝ) : (1+2*π*(100^7*3^7))*(2*C*(J:ℝ)^ε*J*L*z)/J =
      (1+2*π*(100^7*3^7))*(2*C*((J:ℝ)^ε*(L*z))) := by field_simp
  rw [cancel,mul_assoc 2 (H:ℝ)]
  let e := θ+ε-(m-h p m-p/2)
  have e1 : h p m + power p m ≤ e := by unfold e power θ; linarith
  have e2 : 1*ε+(2*p-1+(θ-p/2)) ≤ e := by unfold e h; linarith
  have s := (endpts.weaken ht e1).add (hmain.weaken ht e2)
  exact ((s.scale tp (m-h p m-p/2)).weaken ht (by unfold e; linarith)).le

end GaussCircle.Dual.Low
