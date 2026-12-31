module

public import GaussCircle.Dual.PairGeometry

/-! Physical inequalities on p. 25. We retain the rounded length
throughout, including when it is larger than its defining real power. -/

set_option maxHeartbeats 1000000
@[expose] public noncomputable section
namespace GaussCircle.Dual.Pair
open Finset

variable {T p m : ℝ} {H : ℕ}

theorem width_le (ht : 0 < T) (p m : ℝ) (n : ℕ) :
    width (T^p) (T^(p-m)) (sixthLength T p m) n ≤
      T^((p-m)*n-(p+(ξ p-m)*n)) := by
  have hJ : T^(ξ p-m) ≤ (sixthLength T p m : ℝ) := Nat.le_ceil _
  rw [Real.rpow_sub ht ((p-m)*n),Real.rpow_add ht p,Real.rpow_mul_natCast ht.le,
    Real.rpow_mul_natCast ht.le]
  unfold width
  gcongr

structure Scales (T ρ U j : ℝ) (H : ℕ) : Prop where
  hp : 0 < (H:ℝ)
  hu : (H:ℝ) ≤ U
  size : (H:ℝ)*U ≤ T
  jp : 1 ≤ j
  ju : j ≤ 2*U
  a : width ρ U j 6 ≤ 1
  jv : j*width ρ U j 5 ≤ T^(-(1/50):ℝ)
  hjv : H*j*(width ρ U j 5)^2 ≤ 1

theorem block_height (b : Block T) (ht : 4 ≤ T) (hh : b.H = H) :
    (H:ℝ) = T^(h b.p b.m) := by
  have R := of_block b ht hh
  rw [← hh,h,add_comm,Real.rpow_sub R.t,Real.rpow_one,← SmallH.HT_eq b ht,
    mul_div_cancel_right₀ _ R.t.ne']

theorem mass (ht : 0 < T) (hh : (H:ℝ) = T^(h p m)) :
    (H:ℝ)*T^(p-m) = T^(2*p-1) := by
  rw [hh,← Real.rpow_add ht]
  congr 1
  unfold h
  ring

theorem scales (ht : 1 ≤ T) (hh : (H:ℝ) = T^(h p m))
    (lo : 0.6255 ≤ p) (hi : p ≤ 9/14) (ml : 1/12 ≤ h p m) (mh : m ≤ 1/2) :
    Scales T (T^p) (T^(p-m)) (sixthLength T p m) H := by
  unfold h at ml
  have tp : 0 < T := by linarith
  obtain ⟨jp,_,ju⟩ := sixth_bounds ht (by linarith : 0.6255 ≤ p) mh
  have jp' : 1 ≤ (sixthLength T p m:ℝ) := by exact_mod_cast jp
  have jpos := zero_lt_one.trans_le jp'
  let j : ℝ := sixthLength T p m
  let v := width (T^p) (T^(p-m)) j 5
  have vp : 0 < v := by unfold v j width; positivity
  have v₁ : v ≤ T^(4*p-5*ξ p) := by
    apply (width_le tp p m 5).trans_eq
    congr 1
    push_cast
    ring
  have v₂ : j*v ≤ T^(4*p-4*ξ p-m) := by
    have eq : j*v = T^(p-m)*width (T^p) (T^(p-m)) j 4 := by
      unfold v j width
      field_simp
    rw [eq]
    apply (mul_le_mul_of_nonneg_left (width_le tp p m 4) (by positivity : 0 ≤ T^(p-m))).trans_eq
    rw [← Real.rpow_add tp]
    congr 1
    push_cast
    ring
  refine ⟨by rw [hh]; positivity, ?_, ?_, jp', ?_, ?_, ?_, ?_⟩
  · rw [hh]
    exact Real.rpow_le_rpow_of_exponent_le ht (by unfold h; linarith)
  · rw [mass tp hh]
    exact (Real.rpow_le_rpow_of_exponent_le ht (show 2*p-1 ≤ 1 by linarith)).trans_eq
      (Real.rpow_one _)
  · exact ju.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le ht (by unfold ξ; linarith)) (by norm_num))
  · apply (width_le tp p m 6).trans
    apply Real.rpow_le_one_of_one_le_of_nonpos ht
    push_cast
    unfold ξ
    linarith
  · exact v₂.trans (Real.rpow_le_rpow_of_exponent_le ht (by unfold ξ; linarith))
  · change (H:ℝ)*j*v^2 ≤ 1
    rw [show (H:ℝ)*j*v^2 = (H:ℝ)*(j*v)*v by ring, hh]
    apply (mul_le_mul (mul_le_mul_of_nonneg_left v₂ (by positivity : 0 ≤ T^(h p m)))
      v₁ vp.le (by positivity)).trans
    rw [← Real.rpow_add tp, ← Real.rpow_add tp]
    apply Real.rpow_le_one_of_one_le_of_nonpos ht
    unfold ξ h
    linarith

end GaussCircle.Dual.Pair
