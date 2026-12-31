module

public import GaussCircle.SmallHMiddle

/-! B process on the union of the central stationary windows. -/
@[expose] public noncomputable section
namespace GaussCircle.SmallH.Middle
open VanDerCorput Real Finset

variable {T : ℝ} {b : Block T} {X c : ℝ} (d : Middle b X c)
include d

theorem fresnel_bound : ‖fresnel (window T b.p b.m/4096)‖ ≤ 49 := by
  let A := window T b.p b.m / 4096
  have hw := d.wpos
  have hw' : 8 ≤ width b := by linarith [d.hw]
  have ha : 1 ≤ A * width b := by
    unfold A
    nlinarith [d.hw, d.vge]
  have hu : A ≤ width b/64 := by unfold A; linarith [d.vle]
  have h := quadrature 0 hw' ha hu
  have hs (i) (hi : i ∈ fullWindow 0 (width b) A) :
      |(i : ℝ)-0| ≤ width b ^ 2/64 := (mem_fullWindow.mp hi).trans (by nlinarith)
  have h₁ := quad_bound (by linarith : 1 ≤ width b) (consecutive_Icc _ _) hs
  rw [norm_sub_rev] at h
  have h₂ := (norm_le_norm_sub_add _ _).trans (add_le_add h h₁)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hw.le] at h₂
  change ‖fresnel A‖ ≤ _
  apply (mul_le_mul_iff_of_pos_left hw).mp
  linarith

private theorem quad_error :
    ‖quadraticSum b X c - fresnel (window T b.p b.m/4096) * dualSum b X c‖ ≤
      16 * dualLength T b.p b.m + 5248 * width b := by
  let A := window T b.p b.m / 4096
  let B := fun q => ∑ i ∈ central b X c q, e (quadratic X c q i)
  let z := fun q : ℤ => e (√(X*q)-c/4*q) * (B q - ↑(saddleWeight X q) * fresnel A)
  have he : quadraticSum b X c - fresnel A * dualSum b X c = ∑ q ∈ frequencies b X c, z q := by
    unfold quadraticSum dualSum
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun q _ => ?_
    unfold z B
    ring
  change ‖quadraticSum b X c - fresnel A * dualSum b X c‖ ≤ _
  rw [he]
  have hint (q) (hq : q ∈ frequencies b X c) (h : Interior (frequencies b X c) q) :
      ‖z q‖ ≤ 16 := by
    obtain ⟨hw,ha,hu⟩ := d.window_params hq
    dsimp only [z,B]
    rw [norm_mul, norm_e, one_mul, d.window_eq hq h]
    exact quadrature _ hw ha hu
  have hend (q) (hq : q ∈ frequencies b X c) : ‖z q‖ ≤ 2624 * width b := by
    obtain ⟨hw,_,hu⟩ := d.window_params hq
    have hs (i) (hi : i ∈ central b X c q) :
        |(i : ℝ)-saddlePoint X c q| ≤ (saddleWeight X q)^2/64 := by
      have h := (mem_filter.mp hi).2
      nlinarith
    have hl : ‖B q‖ ≤ 33 * saddleWeight X q :=
      quad_bound (by linarith) (central_consecutive _ _ _ _) hs
    unfold z
    rw [norm_mul, norm_e, one_mul]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith : 0 ≤ saddleWeight X q)]
    have hu' : ‖fresnel A‖ ≤ 49 := d.fresnel_bound
    linarith [mul_le_mul_of_nonneg_left hu' (show 0 ≤ saddleWeight X q by linarith), (d.weights hq).2]
  have hp := d.wpos
  exact (endpoint_bound _ z (by norm_num : (0:ℝ) ≤ 16) (by positivity : 0 ≤ 2624 * width b) hint hend).trans
    (by linarith [frequencies_card b d.hT X c])

/-- Cancellation on the full union of actual central windows, including
both potentially incomplete endpoint windows. -/
theorem core_bound :
    ‖∑ i ∈ core b X c, e (X/(4*i+c))‖ ≤ 6400000 * budget b := by
  have h₁ := quadratic_core b d.hT d.h₁ d.h₂ d.hx d.hX d.hc
  have h₂ := d.quad_error
  have h₃ : ‖dualSum b X c‖ ≤ 128000 * budget b := by
    have h := dualSum_bound b d.hT d.h₁ d.h₂ d.hx d.hX d.hc
    rw [show 1+GaussCircle.h b.p b.m = b.p+b.m by unfold GaussCircle.h; ring] at h
    exact h
  have h₄ := (norm_le_norm_sub_add _ _).trans (add_le_add h₁
    ((norm_le_norm_sub_add _ _).trans (add_le_add h₂ le_rfl)))
  rw [norm_mul] at h₄
  have h₅ := mul_le_mul d.fresnel_bound h₃ (norm_nonneg _) (by norm_num)
  linarith [d.wle, d.nle, d.wpos]

end GaussCircle.SmallH.Middle
