module

public import GaussCircle.Dual.LongLength
public import GaussCircle.Dual.HighTransfer

/-! Geometric bounds for the new length. Both coefficient tolerances decrease. -/
set_option maxHeartbeats 1500000
@[expose] public noncomputable section
namespace GaussCircle.Dual.Longer
open Pair

variable {T p m : ℝ} {H : ℕ}

theorem width_le (ht : 0 < T) (p m : ℝ) (n : ℕ) :
    width (T^p) (T^(p-m)) (longLength T p m) n ≤
      T^((p-m)*n-(p+(ξL p-m)*n)) := by
  have hJ : T^(ξL p-m) ≤ (longLength T p m : ℝ) := Nat.le_ceil _
  rw [Real.rpow_sub ht ((p-m)*n),Real.rpow_add ht p,Real.rpow_mul_natCast ht.le,
    Real.rpow_mul_natCast ht.le]
  unfold width
  gcongr

theorem scales (ht : 1 ≤ T) (hh : (H:ℝ) = T^(h p m))
    (lo : 0.6255 ≤ p) (hi : p ≤ 9/14) (ml : 1/12 ≤ h p m) (mh : m ≤ 1/2) :
    Scales T (T^p) (T^(p-m)) (longLength T p m) H := by
  unfold h at ml
  have tp : 0 < T := by linarith
  obtain ⟨jp,_,ju⟩ := long_bounds ht (by linarith : 0.6255 ≤ p) mh
  have jp' : 1 ≤ (longLength T p m:ℝ) := by exact_mod_cast jp
  have jpos := zero_lt_one.trans_le jp'
  let j : ℝ := longLength T p m
  let v := width (T^p) (T^(p-m)) j 5
  have vp : 0 < v := by unfold v j width; positivity
  have v₁ : v ≤ T^(4*p-5*ξL p) := by
    apply (width_le tp p m 5).trans_eq
    congr 1
    push_cast
    ring
  have v₂ : j*v ≤ T^(4*p-4*ξL p-m) := by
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
      (Real.rpow_le_rpow_of_exponent_le ht (by unfold ξL; linarith)) (by norm_num))
  · apply (width_le tp p m 6).trans
    apply Real.rpow_le_one_of_one_le_of_nonpos ht
    push_cast
    unfold ξL
    linarith
  · exact v₂.trans (Real.rpow_le_rpow_of_exponent_le ht (by unfold ξL; linarith))
  · change (H:ℝ)*j*v^2 ≤ 1
    rw [show (H:ℝ)*j*v^2 = (H:ℝ)*(j*v)*v by ring, hh]
    apply (mul_le_mul (mul_le_mul_of_nonneg_left v₂ (by positivity : 0 ≤ T^(h p m)))
      v₁ vp.le (by positivity)).trans
    rw [← Real.rpow_add tp, ← Real.rpow_add tp]
    apply Real.rpow_le_one_of_one_le_of_nonpos ht
    unfold ξL h
    linarith

theorem compare (ht : 1 ≤ T) (p m : ℝ) : sixthLength T p m ≤ longLength T p m :=
  Nat.ceil_mono (Real.rpow_le_rpow_of_exponent_le ht (by unfold ξ ξL; linarith))

theorem smaller (ht : 1 ≤ T) (lo : 0.6255 ≤ p) (mh : m ≤ 1/2) (n : ℕ) :
    width (T^p) (T^(p-m)) (longLength T p m) n ≤
    width (T^p) (T^(p-m)) (sixthLength T p m) n := by
  have tp : 0 < T := by linarith
  have jp := (sixth_bounds ht lo mh).1
  have j := compare ht p m
  unfold width
  gcongr

theorem guards (ht : 1 ≤ T) (hh : (H:ℝ) = T^(h p m)) (lo : 0.6255 ≤ p)
    (mh : m ≤ 1/2) :
    Balance (T^p) (T^(p-m)) (width (T^p) (T^(p-m)) (longLength T p m) 5) H := by
  have tp : 0 < T := by linarith
  have w := smaller ht lo mh 5
  have hn : 0 ≤ width (T^p) (T^(p-m)) (longLength T p m) 5 := by unfold width; positivity
  obtain ⟨a,b,c⟩ := balance ht hh lo mh
  constructor
  · apply le_trans _ a; gcongr
  · apply le_trans _ b; gcongr
  · apply le_trans _ c; gcongr

theorem thin (ht : 1 ≤ T) (lo : 0.6255 ≤ p) (mh : m ≤ 1/2)
    (big : largeCutoff < T) :
    T^(p-m)/(longLength T p m:ℝ)^5 ≤ 1/200 := by
  have tp : 0 < T := by linarith
  have jp := (sixth_bounds ht lo mh).1
  have j := compare ht p m
  apply le_trans _ (freq_small ht lo mh big)
  gcongr

end GaussCircle.Dual.Longer
