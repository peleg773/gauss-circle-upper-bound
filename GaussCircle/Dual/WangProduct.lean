module

public import GaussCircle.Dual.WangFactor

/-! Individual product estimate (40) for arbitrary translated boxes.
The short sum is padded to ⌈Jr+1⌉ terms. -/
set_option maxHeartbeats 1400000
@[expose] public noncomputable section
namespace GaussCircle.Dual.Wang
open MeasureTheory Set Sieve Sieve.Separation.Whitney

variable {J M n : ℕ} {D Δ A t : ℝ} {b : Fin J → ℂ}

theorem product_box (hj : 0 < J) (hd : 0 < D) (hp : 0 < Δ) (ha : 0 < A)
    (src : FiveLevels M D A) (R : Rect J) (len : (J:ℝ)*mesh n + 1 ≤ M)
    (hb : ∀ k, ‖b k‖ ≤ 1) (ht : 0 < t) (c : Point) :
    volume.real ({y | t < ‖R.weight b n (y+c)‖} ∩ window J D Δ (1/2)) /
      volume.real (window J D Δ (1/2)) ≤
      (2*A*(M:ℝ)^15)/t^15 + (2*A*(M:ℝ)^5/D)/t^10 := by
  let W := window J D Δ (1/2)
  let E (S : Finset (Fin J)) := {y | √t < ‖factor b S (y+c)‖} ∩ W
  have h (S : Finset (Fin J)) (hs : Fits S (mesh n)) :
      volume.real (E S) / volume.real W ≤ A * tails M D (√t) :=
    factor_levels hj hd hp ha src hs len hb (Real.sqrt_pos.mpr ht) c
  have sub : {y | t < ‖R.weight b n (y+c)‖} ∩ W ⊆ E (R.left n) ∪ E (R.right n) := by
    rintro y ⟨hy,hw⟩
    by_cases hl : √t < ‖factor b (R.left n) (y+c)‖
    · exact Or.inl ⟨hl,hw⟩
    refine Or.inr ⟨?_,hw⟩
    change t < ‖R.weight b n (y+c)‖ at hy
    rw [Rect.weight,norm_mul,Complex.norm_conj] at hy
    by_contra! hr
    exact (not_le_of_gt hy) ((mul_le_mul (le_of_not_gt hl) (le_of_not_gt hr)
      (norm_nonneg _) (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt ht.le))
  have fin (S) : volume (E S) ≠ ⊤ :=
    measure_ne_top_of_subset inter_subset_right isCompact_Icc.measure_ne_top
  have sum := (measureReal_mono sub (measure_union_ne_top (fin _) (fin _))).trans
    (measureReal_union_le _ _)
  apply (div_le_div_of_nonneg_right sum measureReal_nonneg).trans
  rw [add_div]
  refine (add_le_add (h _ (fibre_fits ..)) (h _ (fibre_fits ..))).trans_eq ?_
  unfold tails
  rw [show (√t)^30 = ((√t)^2)^15 by ring,show (√t)^20 = ((√t)^2)^10 by ring,
    Real.sq_sqrt ht.le]
  ring

def pad (x : ℝ) := ⌈x+1⌉₊

theorem pad_bounds {x : ℝ} (hd : 0 < D) (hu : 4*D ≤ 1)
    (hx : D^(-(1/4:ℝ)) ≤ x) :
    0 < pad x ∧ x+1 ≤ (pad x:ℝ) ∧ (pad x:ℝ) ≤ 3*x ∧ ((pad x:ℝ)^4)⁻¹ ≤ 4*D := by
  have h1 : 1 ≤ D^(-(1/4:ℝ)) := by
    rw [Real.rpow_neg hd.le,← one_div,one_le_div (by positivity)]
    exact Real.rpow_le_one hd.le (by linarith) (by norm_num)
  have xp : 1 ≤ x := h1.trans hx
  have a : x+1 ≤ (pad x:ℝ) := Nat.le_ceil _
  have b : (pad x:ℝ) < x+1+1 := Nat.ceil_lt_add_one (by linarith)
  refine ⟨Nat.cast_pos.mp (show 0 < (pad x:ℝ) by linarith),a,by linarith,?_⟩
  have e := pow_le_pow_left₀ (zero_le_one.trans h1)
    (hx.trans (by linarith : x ≤ (pad x:ℝ))) 4
  rw [← Real.rpow_mul_natCast hd.le,show -(1/4:ℝ)*(↑(4:ℕ):ℝ) = -1 by norm_num,
      Real.rpow_neg_one] at e
  have pp : 0 < (pad x:ℝ) := by linarith
  have h := (inv_le_inv₀ (pow_pos pp 4) (inv_pos.mpr hd)).mpr e
  rw [inv_inv] at h
  linarith

def price (A : ℝ) := 2*A*3^15

theorem product_levels (hj : 0 < J) (hd : 0 < D) (hp : 0 < Δ) (ha : 0 < A)
    (hu : 4*D ≤ 1) (hl : D^(-(1/4:ℝ)) ≤ J*mesh n)
    (src : FiveLevels (pad (J*mesh n)) D A) (R : Rect J) (hb : ∀ k, ‖b k‖ ≤ 1)
    (c : Point) (t : ℝ) (ht : 0 < t) :
    volume.real ({y | t < ‖R.weight b n (y+c)‖} ∩ window J D Δ (1/2)) /
      volume.real (window J D Δ (1/2)) ≤
      (price A*(J*mesh n)^15)/t^15 + (price A*(J*mesh n)^5/D)/t^10 := by
  obtain ⟨_,len,u,_⟩ := pad_bounds hd hu hl
  apply (product_box hj hd hp ha src R len hb ht c).trans
  have rp := mesh_pos n
  have x := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) _) u 15
  have y := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) _) u 5
  rw [mul_pow 3] at x y
  unfold price
  rw [mul_assoc (2*A),mul_assoc (2*A) ((3:ℝ)^15)]
  have e : (3:ℝ)^5*(J*mesh n)^5 ≤ 3^15*(J*mesh n)^5 :=
    mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  exact add_le_add
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left x (by positivity)) (by positivity))
    (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (y.trans e) (by positivity)) hd.le) (by positivity))

end GaussCircle.Dual.Wang
