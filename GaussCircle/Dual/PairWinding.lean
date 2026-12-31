module

public import GaussCircle.Dual.PairInversion
public import GaussCircle.Dual.PairBound

/-! For a positive displacement, locate the winding number n and
bound the relative error in the ninth root by the fifth coefficient test.
All constants are independent of the length J. -/
set_option maxHeartbeats 1400000
@[expose] public noncomputable section
namespace GaussCircle.Dual.Pair
open Real Finset

variable {T ρ U r k n : ℝ} {H J : ℕ} {s t : ℕ × ℕ}

/-- A fixed power saving on the two ratios in [C, (4.6)]. -/
def thinRatio : ℝ := 1/10^40

structure Oriented (T ρ U r : ℝ) (H J : ℕ) (s t : ℕ × ℕ) (k n : ℝ) : Prop where
  R : Rectangle T ρ U H
  S : Scales T ρ U J H
  start : s ∈ sites H (band U)
  finish : t ∈ sites H (band U)
  pos : 0 < r
  top : r ≤ (2000*2^6)*width ρ U J 6
  small : width ρ U J 5 / r ≤ thinRatio
  diff : (t.2:ℝ) = s.2+k
  lo : r*U ≤ k
  hi : k < 2*r*U
  wind : |fourth T s-fourth T t-n| ≤ ((J:ℝ)^4)⁻¹
  close : |coeffs T 0 s 4 - coeffs T 0 t 4| ≤ ((J:ℝ)^5)⁻¹

namespace Oriented
variable (o : Oriented T ρ U r H J s t k n)
include o

theorem pos_k : 0 < k := (mul_pos o.pos o.R.u).trans_le o.lo

theorem data {a : ℕ × ℕ} (ha : a ∈ sites H (band U)) :
    0 < (a.1:ℝ) ∧ (H:ℝ) ≤ a.1 ∧ (a.1:ℝ) ≤ 2*H ∧
    0 < (a.2:ℝ) ∧ U/100 ≤ a.2 ∧ (a.2:ℝ) ≤ 2*U := by
  obtain ⟨hh,hq⟩ := mem_product.mp ha
  have hl : (H:ℝ) ≤ a.1 := by exact_mod_cast (mem_Ico.mp hh).1
  have hu : (a.1:ℝ) ≤ 2*H := by exact_mod_cast (mem_Ico.mp hh).2.le
  exact ⟨o.S.hp.trans_le hl,hl,hu,band_pos o.R.u _ hq,band_bounds o.R.u hq⟩

theorem short : r ≤ 2 := by
  apply (mul_le_mul_iff_left₀ o.R.u).mp
  linarith only [o.lo,o.diff,(o.data o.finish).2.2.2.2.2,(o.data o.start).2.2.2.1]

theorem fifth_range :
    (ρ/U^5)/10^5 ≤ fifth T s ∧ fifth T s ≤ 10^10*(ρ/U^5) := by
  rw [fifth_ordinate o.R.t s (o.data o.start).2.2.2.1]
  have hu := o.R.u
  have hr := o.R.rho
  obtain ⟨hl,hh⟩ := ordinate_bounds o.R o.start 5
  constructor
  · apply le_trans _ (mul_le_mul_of_nonneg_left hl (by norm_num : (0:ℝ) ≤ 7/256))
    field_simp
    norm_num
  · apply (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 7/256)).trans
    field_simp
    norm_num

theorem fifth_gap : |fifth T t - fifth T s| ≤ 1/(J:ℝ)^5 := by
  have he (a : ℕ × ℕ) (ha : a ∈ sites H (band U)) : fifth T a = coeffs T 0 a 4 := by
    rw [fifth_ordinate o.R.t a (o.data ha).2.2.2.1]
    norm_num [ordinate,coeffs,div_eq_mul_inv,mul_inv]
    ring
  rw [he s o.start,he t o.finish,abs_sub_comm,one_div]
  exact o.close

theorem deviation : |relativeRootError s t| ≤ 10^5*width ρ U J 5 := by
  obtain ⟨hs,_,_,qs,_⟩ := o.data o.start
  obtain ⟨ht,_,_,qt,_⟩ := o.data o.finish
  have hu := o.R.u
  have hr := o.R.rho
  have hj := zero_lt_one.trans_le o.S.jp
  have pos : 0 ≤ 1+relativeRootError s t := by
    unfold relativeRootError primeRoot
    rw [add_sub_cancel]
    positivity
  have hp := (show 0 < ρ/U^5/10^5 by positivity).trans_le o.fifth_range.1
  have he := fifth_prime_ratio o.R.t s t hs ht qs qt
  have hu' := o.fifth_gap
  rw [he,← mul_sub_one,abs_mul,abs_of_pos hp] at hu'
  have h := root_power_distance pos (by norm_num : (1:ℝ) ≤ 9/2)
  rw [add_sub_cancel_left] at h
  apply (mul_le_mul_iff_right₀ (show 0 < ρ/U^5/10^5 by positivity)).mp
  apply (mul_le_mul o.fifth_range.1 h (abs_nonneg _) hp.le).trans
  apply hu'.trans_eq
  unfold width
  field_simp

theorem winding_range : Z ρ U r/10^6 ≤ n ∧ n ≤ 10^12 * Z ρ U r := by
  have up := o.R.u
  have rp := o.pos
  have hp := o.R.rho
  have hj := zero_lt_one.trans_le o.S.jp
  have kp := o.pos_k
  have zp : 0 < Z ρ U r := by unfold Z; positivity
  obtain ⟨_,_,_,qs,_⟩ := o.data o.start
  obtain ⟨_,_,_,qt,_,tmax⟩ := o.data o.finish
  have eq : fourth T s-fourth T t-n =
      (10/7)*k*fifth T s-n + (10/7)*t.2*(fifth T t-fifth T s) := by
    rw [fourth_fifth T s qs,fourth_fifth T t qt]
    linear_combination (10/7)*fifth T s * o.diff
  have err : |(10/7)*k*fifth T s-n| ≤ 6*thinRatio*Z ρ U r := by
    have he := o.wind
    rw [eq] at he
    have ge : |(10/7)*t.2*(fifth T t-fifth T s)| ≤ (10/7)*(2*U)*(1/(J:ℝ)^5) := by
      rw [abs_mul,abs_of_pos (by positivity : 0 < (10/7:ℝ)*t.2)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left tmax (by norm_num)) o.fifth_gap
        (abs_nonneg _) (by positivity)
    have h4 : ((J:ℝ)^4)⁻¹ ≤ 2*U/(J:ℝ)^5 := by
      field_simp
      exact o.S.ju
    have h5 : U/(J:ℝ)^5 ≤ thinRatio * Z ρ U r := by
      apply le_trans _ (mul_le_mul_of_nonneg_right o.small zp.le)
      unfold width Z
      exact le_of_eq (by field_simp)
    have tr := abs_sub_le ((10/7)*k*fifth T s-n) (-((10/7)*t.2*(fifth T t-fifth T s))) 0
    rw [sub_zero,sub_neg_eq_add,sub_zero,abs_neg] at tr
    rw [show (10/7:ℝ)*(2*U)*(1/(J:ℝ)^5) = 20/7*(U/(J:ℝ)^5) by ring] at ge
    rw [show 2*U/(J:ℝ)^5 = 2*(U/(J:ℝ)^5) by ring] at h4
    linarith only [tr,he,ge,h4,h5,show 0 ≤ U/(J:ℝ)^5 by positivity]
  have lo : Z ρ U r/10^5 ≤ k*fifth T s := by
    apply le_trans _ (mul_le_mul o.lo o.fifth_range.1 (by positivity) kp.le)
    unfold Z
    exact le_of_eq (by field_simp)
  have hi : k*fifth T s ≤ 2*10^10*Z ρ U r := by
    have fp := (show 0 ≤ ρ/U^5/10^5 by positivity).trans o.fifth_range.1
    apply (mul_le_mul o.hi.le o.fifth_range.2 fp (by positivity)).trans_eq
    unfold Z
    field_simp
  unfold thinRatio at err
  constructor <;> linarith only [lo,hi,(abs_le.mp err).1,(abs_le.mp err).2,zp]

end Oriented
end GaussCircle.Dual.Pair
