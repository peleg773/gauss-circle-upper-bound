module

public import GaussCircle.Dual.PairDyads

/-! The cutoff and the three factors in the last two displays on
page 25, before summing over the occupied frequency dyads. -/

set_option maxHeartbeats 1000000
@[expose] public noncomputable section
namespace GaussCircle.Dual.Pair
open Finset

variable {T p m ρ U v r c : ℝ} {H : ℕ}

structure Balance (ρ U v : ℝ) (H : ℕ) : Prop where
  cubic : H*ρ*v^3 ≤ U^3
  square : ρ*v^2 ≤ U^3
  linear : ρ*v ≤ H*U^3

theorem balance (ht : 1 ≤ T) (hh : (H:ℝ) = T^(h p m))
    (lo : 0.6255 ≤ p) (mh : m ≤ 1/2) :
    Balance (T^p) (T^(p-m)) (width (T^p) (T^(p-m)) (sixthLength T p m) 5) H := by
  have tp : 0 < T := by linarith
  let v := width (T^p) (T^(p-m)) (sixthLength T p m) 5
  have vp : 0 ≤ v := by unfold v width; positivity
  have vb : v ≤ T^(4*p-5*ξ p) := by
    apply (width_le tp p m 5).trans_eq
    congr 1
    push_cast
    ring
  constructor
  · apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ vp vb 3)
      (by positivity : 0 ≤ (H:ℝ)*T^p)).trans
    rw [hh,← Real.rpow_mul_natCast tp.le,← Real.rpow_mul_natCast tp.le,
      ← Real.rpow_add tp,← Real.rpow_add tp]
    apply Real.rpow_le_rpow_of_exponent_le ht
    push_cast
    unfold h ξ
    linarith
  · apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ vp vb 2)
      (by positivity : 0 ≤ T^p)).trans
    rw [← Real.rpow_mul_natCast tp.le,← Real.rpow_mul_natCast tp.le,← Real.rpow_add tp]
    apply Real.rpow_le_rpow_of_exponent_le ht
    push_cast
    unfold ξ
    linarith
  · apply (mul_le_mul_of_nonneg_left vb (by positivity : 0 ≤ T^p)).trans
    rw [hh,← Real.rpow_mul_natCast tp.le,← Real.rpow_add tp,← Real.rpow_add tp]
    apply Real.rpow_le_rpow_of_exponent_le ht
    push_cast
    unfold h ξ
    linarith

def scale (ρ U v r : ℝ) := ρ*v*r/U^3
def Q (c ρ U v r : ℝ) := ⌊c*scale ρ U v r⌋₊
def Z (ρ U r : ℝ) := ρ*r/U^4

theorem cutoff_bounds (B : Balance ρ U v H) (hp : 0 < (H:ℝ))
    (ρp : 0 < ρ) (up : 0 < U) (vp : 0 ≤ v) (rp : 0 < r) (cp : 0 < c) (cu : c ≤ 1) :
    let q : ℝ := Q c ρ U v r
    q*(H*v^2/r) ≤ c ∧ q/Real.sqrt (Z ρ U r*(U*r)) ≤ 1 ∧ Real.sqrt (q/(H*r)) ≤ 1 := by
  intro q
  have sp : 0 ≤ scale ρ U v r := by unfold scale; positivity
  have qle : q ≤ c*scale ρ U v r := Nat.floor_le (by positivity)
  have qb := qle.trans (mul_le_of_le_one_left sp cu)
  have zp : 0 < Z ρ U r*(U*r) := by unfold Z; positivity
  have qp : 0 ≤ q := Nat.cast_nonneg _
  refine ⟨?_,?_,?_⟩
  · apply (mul_le_mul_of_nonneg_right qle (by positivity : 0 ≤ H*v^2/r)).trans
    rw [show c*scale ρ U v r*(H*v^2/r) = c*(H*ρ*v^3/U^3) by unfold scale; field_simp]
    exact mul_le_of_le_one_right cp.le ((div_le_one (by positivity)).mpr B.cubic)
  · rw [div_le_one (Real.sqrt_pos.mpr zp)]
    apply qb.trans
    apply Real.le_sqrt_of_sq_le
    rw [show (scale ρ U v r)^2 = (ρ*v^2/U^3)*(Z ρ U r*(U*r)) by unfold scale Z; field_simp]
    exact mul_le_of_le_one_left zp.le ((div_le_one (by positivity)).mpr B.square)
  · apply Real.sqrt_le_iff.mpr
    refine ⟨zero_le_one,?_⟩
    rw [one_pow,div_le_one (by positivity)]
    apply qb.trans
    unfold scale
    rw [div_le_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_right B.linear rp.le).trans_eq (by ring)

end GaussCircle.Dual.Pair
