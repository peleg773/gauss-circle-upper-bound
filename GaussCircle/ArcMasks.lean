module

public import GaussCircle.ArcAbel

/-! Removing the derivative masks in §7.1 before taking a moment.
The same three interval coordinates suffice at every physical point. -/
set_option maxHeartbeats 800000
@[expose] public noncomputable section
namespace GaussCircle.Arc
open Real Finset

theorem coeff_split (K L : ℝ) (m : Mask) (a : ℤ × ℤ) :
    coeff K L m a =
      ((a.1:ℝ)/K)^(m 0).val * (√a.1/√K)^(m 2).val *
      ((a.2:ℝ)/L)^((m 0).val+(m 1).val+(m 2).val) *
      (((a.2:ℝ)/√a.1)/(L/√K))^(m 3).val := by
  simp [coeff, Fin.prod_univ_succ, frequency, scale, div_eq_mul_inv, mul_pow, pow_add]
  ring

variable {K L c : ℝ}

private theorem sqrt_ratio {x y : ℝ} (hc : 1 ≤ c)
    (hx : 0 ≤ x) (hy : 0 < y) (h : x ≤ c*y) : √x/√y ≤ c := by
  rw [← Real.sqrt_div hx]
  exact (Real.sqrt_le_sqrt ((div_le_iff₀ hy).mpr h)).trans
    (by nlinarith [Real.sq_sqrt (zero_le_one.trans hc)])

private theorem basic {x y : ℝ} {d n : ℕ} (hc : 1 ≤ c)
    (hx : 0 ≤ x) (hy : 0 < y) (h : x ≤ c*y) (hn : n ≤ d) :
    0 ≤ x ∧ 0 ≤ (x/y)^n ∧ (x/y)^n ≤ c^d :=
  ⟨hx, by positivity, (pow_le_pow_left₀ (by positivity) ((div_le_iff₀ hy).mpr h) n).trans
    (pow_le_pow_right₀ hc hn)⟩

private theorem mask_last (hK : 0 < K) (hL : 0 < L) (hc : 1 ≤ c)
    (m : Mask) (J : Cuts) (a : ℤ × ℤ) (ha : a ∈ support K L c J) :
    0 ≤ (a.2:ℝ)/√a.1 ∧ 0 ≤ (((a.2:ℝ)/√a.1)/(L/√K))^(m 3).val ∧
      (((a.2:ℝ)/√a.1)/(L/√K))^(m 3).val ≤ c^2 := by
  have cp := zero_lt_one.trans_le hc
  obtain ⟨⟨hk,_⟩,⟨hl,hu⟩⟩ := (mem_support.mp ha).1
  have kp := lt_of_lt_of_le (div_pos hK cp) hk
  have lp := lt_of_lt_of_le (div_pos hL cp) hl
  have r := sqrt_ratio hc hK.le kp ((div_le_iff₀' cp).mp hk)
  have e : ((a.2:ℝ)/√a.1)/(L/√K) = ((a.2:ℝ)/L)*(√K/√a.1) := by
    simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]; ring
  refine ⟨by positivity, by positivity, ?_⟩
  rw [e]
  refine (pow_le_pow_left₀ (by positivity) (mul_le_mul ((div_le_iff₀ hL).mpr hu)
    r (by positivity) cp.le) _).trans ?_
  rw [← sq]
  simpa using pow_le_pow_right₀ (by nlinarith : 1 ≤ c^2) (show (m 3).val ≤ 1 by omega)

private theorem mask_first (hK : 0 < K) (hc : 1 ≤ c) (m : Mask) (J : Cuts)
    (a : ℤ × ℤ) (ha : a ∈ support K L c J) :
    0 ≤ (a.1:ℝ) ∧ 0 ≤ ((a.1:ℝ)/K)^(m 0).val ∧ ((a.1:ℝ)/K)^(m 0).val ≤ c := by
  have ⟨h,u⟩ := (mem_support.mp ha).1.1
  simpa using basic hc ((div_pos hK (zero_lt_one.trans_le hc)).le.trans h) hK u
    (show (m 0).val ≤ 1 by omega)

private theorem mask_root (hK : 0 < K) (hc : 1 ≤ c) (m : Mask) (J : Cuts)
    (a : ℤ × ℤ) (ha : a ∈ support K L c J) :
    0 ≤ (a.1:ℝ) ∧ 0 ≤ (√a.1/√K)^(m 2).val ∧ (√a.1/√K)^(m 2).val ≤ c := by
  have ⟨h,u⟩ := (mem_support.mp ha).1.1
  have hp := (div_pos hK (zero_lt_one.trans_le hc)).le.trans h
  refine ⟨hp, by positivity, ?_⟩
  refine (pow_le_pow_left₀ (by positivity) (sqrt_ratio hc hp hK u) _).trans ?_
  simpa using pow_le_pow_right₀ hc (show (m 2).val ≤ 1 by omega)

private theorem mask_l (hL : 0 < L) (hc : 1 ≤ c) (m : Mask) (J : Cuts)
    (a : ℤ × ℤ) (ha : a ∈ support K L c J) :
    0 ≤ (a.2:ℝ) ∧ 0 ≤ ((a.2:ℝ)/L)^((m 0).val+(m 1).val+(m 2).val) ∧
      ((a.2:ℝ)/L)^((m 0).val+(m 1).val+(m 2).val) ≤ c^3 := by
  have ⟨h,u⟩ := (mem_support.mp ha).1.2
  exact basic hc ((div_pos hL (zero_lt_one.trans_le hc)).le.trans h) hL u (by omega)

theorem peak_le_zero_mask (hK : 0 < K) (hL : 0 < L) (hc : 1 ≤ c) (m : Mask) (x : Point) :
    peak K L c m x ≤ c^7 * peak K L c 0 x := by
  have cp := zero_lt_one.trans_le hc
  have hp := peak_nonneg K L c 0 x
  have hz (J : Cuts) :
      ‖∑ a ∈ support K L c J, e (∑ i, x i * frequency a i)‖ ≤ peak K L c 0 x := by
    simpa only [prefixSum, coeff_zero, Complex.ofReal_one, one_mul] using
      prefix_le_peak K L c 0 J x
  have h₃ := section_ratio.weight (C := c^2) (fun y => (y/(L/√K))^(m 3).val)
    (by positivity) hp (mask_last hK hL hc m) (by intros; gcongr) hz
  have h₁ := section_l.weight (C := c^3)
    (fun y => (y/L)^((m 0).val+(m 1).val+(m 2).val))
    (by positivity) (by positivity) (mask_l hL hc m) (by intros; gcongr) h₃
  have h₂ := section_k.weight (C := c) (fun y => (√y/√K)^(m 2).val)
    cp.le (by positivity) (mask_root hK hc m) (by intros; gcongr) h₁
  have h₀ := section_k.weight (C := c) (fun y => (y/K)^(m 0).val)
    cp.le (by positivity) (mask_first hK hc m) (by intros; gcongr) h₂
  obtain ⟨J,hJ⟩ := peak_attained K L c m x
  rw [hJ]
  refine le_trans ?_ (le_trans (h₀ J) (le_of_eq (by ring)))
  simp only [prefixSum, coeff_split, Complex.ofReal_mul, mul_assoc, le_refl]

end GaussCircle.Arc
