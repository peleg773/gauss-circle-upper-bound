/-
Adapted from Marcin Bartosiak's gauss-circle-23-74 (Apache-2.0).
Modified imports, namespaces and statements. See PairProvenance.md.
-/
module

public import GaussCircle.Dual.Middle

set_option maxHeartbeats 1000000
@[expose] public noncomputable section
namespace GaussCircle.Dual.Pair
open Finset


/-- Uniform first-order expansion across the complete original dual
    rectangle, including interchanged endpoints and negative shifts. -/
theorem seventh_power {r : ℝ} (rp : 0 ≤ r) (ru : r ≤ 200) :
    |r-1| ≤ |r^7-1| ∧ |r^7-1-7*(r-1)| ≤ (10:ℝ)^13*|r-1|^2 := by
  have f : r^7-1=(r-1)*(1+r+r^2+r^3+r^4+r^5+r^6) := by ring
  have g : r^7-1-7*(r-1)=(r-1)^2*(6+5*r+4*r^2+3*r^3+2*r^4+r^5) := by ring
  have a : 1 ≤ 1+r+r^2+r^3+r^4+r^5+r^6 := by
    linarith only [rp,pow_nonneg rp 2,pow_nonneg rp 3,pow_nonneg rp 4,pow_nonneg rp 5,pow_nonneg rp 6]
  have b : 6+5*r+4*r^2+3*r^3+2*r^4+r^5 ≤ (10:ℝ)^13 := by
    calc _ ≤ 6+5*200+4*(200:ℝ)^2+3*200^3+2*200^4+200^5 := by gcongr
         _ ≤ _ := by norm_num
  constructor
  · rw [f,abs_mul,abs_of_nonneg (zero_le_one.trans a)]
    exact le_mul_of_one_le_right (abs_nonneg _) a
  · rw [g,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 6+5*r+4*r^2+3*r^3+2*r^4+r^5),abs_pow,mul_comm]
    exact mul_le_mul_of_nonneg_right b (sq_nonneg _)

/-- Convert the seventh-power shift to the integer-remainder width.
    The assumptions record the original rectangle and the two
    coordinate bounds separately, so signed k may have either sign. -/
theorem shift_remainder {U H j v A E q h k w r : ℝ} (up : 0 < U) (hp : 0 < H)
    (_jp : 0 ≤ j) (_vp : 0 ≤ v) (_ap : 0 ≤ A) (_ep : 0 ≤ E)
    (ql : U/100 ≤ q) (qu : q ≤ 2*U) (hl : H ≤ h) (hu : h ≤ 2*H)
    (rp : 0 ≤ r) (ru : r ≤ 200) (ratio : k=q*(r-1))
    (width : |k| ≤ A*U*v) (err : |w-h*(r^7-1)| ≤ E*H*j*v/U) :
    |q*w-7*h*k| ≤ 2*E*(H*j*v)+(4*(10:ℝ)^13*(100*A)^2)*(H*U*v^2) := by
  have qp := (div_pos up (by norm_num : (0:ℝ)<100)).trans_le ql
  have hpos := hp.trans_le hl
  have frac : |r-1| ≤ 100*A*v := by
    rw [ratio,abs_mul,abs_of_pos qp] at width
    have lower := mul_le_mul_of_nonneg_right ql (abs_nonneg (r-1))
    apply (mul_le_mul_iff_right₀ up).mp
    nlinarith only [lower,width]
  have second := (seventh_power rp ru).2.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (abs_nonneg _) frac 2) (by norm_num))
  have eq : q*w-7*h*k = q*(w-h*(r^7-1))+q*h*(r^7-1-7*(r-1)) := by rw [ratio]; ring
  rw [eq]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul,abs_of_pos qp,abs_of_pos (mul_pos qp hpos)]
  have e₁ := mul_le_mul qu err (abs_nonneg _) (by positivity)
  have e₂ := mul_le_mul (mul_le_mul qu hu hpos.le (by positivity)) second (abs_nonneg _) (by positivity)
  apply (add_le_add e₁ e₂).trans_eq
  field_simp; ring

/-- The two axes only contain diagonal pairs once the integer shifts
    are shorter than one. The quantitative real bounds precede rounding. -/
theorem shift_axes {U H j v E q h k w r : ℝ} (up : 0 < U) (hp : 0 < H)
    (jp : 0 ≤ j) (vp : 0 ≤ v) (ep : 0 ≤ E) (hu : H ≤ U)
    (qp : 0 < q) (qu : q ≤ 2*U) (hl : H ≤ h) (rp : 0 ≤ r) (ru : r ≤ 200)
    (ratio : k=q*(r-1)) (err : |w-h*(r^7-1)| ≤ E*H*j*v/U) :
    (k=0 → |w| ≤ E*j*v) ∧ (w=0 → |k| ≤ 2*E*j*v) := by
  have hpos := hp.trans_le hl
  have coeff : 0 ≤ E*j*v := by positivity
  constructor
  · intro z
    have eq := (mul_eq_zero.mp (ratio.symm.trans z)).resolve_left qp.ne'
    have r₁ : r=1 := sub_eq_zero.mp eq
    rw [r₁,one_pow,sub_self,mul_zero,sub_zero] at err
    apply err.trans
    apply (div_le_iff₀ up).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hu coeff]
  · intro z
    rw [z,zero_sub,abs_neg,abs_mul,abs_of_pos hpos] at err
    have src := mul_le_mul_of_nonneg_left (seventh_power rp ru).1 hpos.le
    have left := mul_le_mul_of_nonneg_right hl (abs_nonneg (r-1))
    have e := (le_div_iff₀ up).mp (left.trans (src.trans err))
    rw [ratio,abs_mul,abs_of_pos qp]
    apply (mul_le_mul_of_nonneg_right qu (abs_nonneg _)).trans
    apply (mul_le_mul_iff_right₀ hp).mp
    nlinarith only [e]

end GaussCircle.Dual.Pair
