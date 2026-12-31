module

public import GaussCircle.Bounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Keep multiplicative constants separate from the powers of T
when transforming the three terms in (35). -/
@[expose] public noncomputable section
namespace GaussCircle.Dual

structure Size (T x C a : ℝ) : Prop where
  nonneg : 0 ≤ x
  pos : 0 < C
  le : x ≤ C*T^a

namespace Size

variable {T x y C D a b : ℝ}

theorem mul (hx : Size T x C a) (hy : Size T y D b) (ht : 0 < T) :
    Size T (x*y) (C*D) (a+b) := by
  refine ⟨mul_nonneg hx.nonneg hy.nonneg,mul_pos hx.pos hy.pos,?_⟩
  rw [Real.rpow_add ht, mul_mul_mul_comm]
  exact mul_le_mul hx.le hy.le hy.nonneg (hx.nonneg.trans hx.le)

theorem scale (hx : Size T x C a) (ht : 0 < T) (b : ℝ) :
    Size T (T^b*x) C (b+a) := by
  refine ⟨mul_nonneg (by positivity) hx.nonneg,hx.pos,?_⟩
  rw [Real.rpow_add ht, mul_left_comm]
  exact mul_le_mul_of_nonneg_left hx.le (by positivity)

theorem weaken (hx : Size T x C a) (ht : 1 ≤ T) (hab : a ≤ b) : Size T x C b :=
  ⟨hx.nonneg,hx.pos,hx.le.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le ht hab) hx.pos.le)⟩

theorem add (hx : Size T x C a) (hy : Size T y D a) :
    Size T (x+y) (C+D) a := by
  refine ⟨add_nonneg hx.nonneg hy.nonneg,add_pos hx.pos hy.pos,?_⟩
  rw [add_mul]
  exact add_le_add hx.le hy.le

theorem pow (hx : Size T x C a) (ht : 0 < T) {q : ℝ} (hq : 0 ≤ q) :
    Size T (x^q) (C^q) (a*q) := by
  refine ⟨Real.rpow_nonneg hx.nonneg _, Real.rpow_pos_of_pos hx.pos _, ?_⟩
  have h := Real.rpow_le_rpow hx.nonneg hx.le hq
  rwa [Real.mul_rpow hx.pos.le (by positivity), ← Real.rpow_mul ht.le] at h

theorem div_lower (hx : Size T x C a) (ht : 0 < T) (hd : 0 < D)
    (hl : D*T^b ≤ y) : Size T (x/y) (C/D) (a-b) := by
  have ht' := Real.rpow_pos_of_pos ht b
  have h := mul_pos hd ht'
  refine ⟨div_nonneg hx.nonneg (h.le.trans hl), div_pos hx.pos hd, ?_⟩
  rw [Real.rpow_sub ht, div_mul_div_comm]
  exact div_le_div₀ (hx.nonneg.trans hx.le) hx.le h hl

theorem apply_constant (hx : Size T x C a) (hd : 0 < D) :
    Size T (D*x) (D*C) a := by
  refine ⟨mul_nonneg hd.le hx.nonneg, mul_pos hd hx.pos, ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hx.le hd.le

end Size
end GaussCircle.Dual
