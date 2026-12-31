module

public import GaussCircle.Dual.PairWinding

/-! The denominator and harmonic windows in [C, (4.6)–(4.9)].
Only the harmonic window remains after summing the first denominator. -/
set_option maxHeartbeats 1400000
@[expose] public noncomputable section
namespace GaussCircle.Dual.Pair
open Real Finset

variable {T ρ U r k n : ℝ} {H J : ℕ} {s t : ℕ × ℕ}

def slack (ρ U j r : ℝ) := 10^31*(width ρ U j 5/r)^2
def shiftConst : ℝ := 10^40

namespace Oriented
variable (o : Oriented T ρ U r H J s t k n)
include o

theorem ratio_small : 10^5 * width ρ U J 5 ≤ r/4 := by
  have he := (div_le_iff₀ o.pos).mp o.small
  unfold thinRatio at he
  linarith only [he,o.pos]

theorem denominator :
    r/4 ≤ primeRoot s t-1 ∧
    |(s.2:ℝ)-k/(primeRoot s t-1)| ≤ 8*U*(10^5*width ρ U J 5)/r := by
  obtain ⟨_,_,_,qs,_,su⟩ := o.data o.start
  obtain ⟨_,_,_,qt,_,tu⟩ := o.data o.finish
  have hp := o.R.u
  have hr := o.R.rho
  exact denominator_window hp o.pos qs qt su tu o.diff o.lo
    (by unfold width; positivity) o.ratio_small o.deviation

theorem root_range : 1 ≤ primeRoot s t ∧ primeRoot s t-1 ≤ 1 ∧
    primeRoot s t-1 ≤ 300*r := by
  obtain ⟨hs,hl,_,qs,sl,_⟩ := o.data o.start
  obtain ⟨ht,_,th,qt,_,tu⟩ := o.data o.finish
  have h1 : 1 ≤ primeRoot s t := by linarith only [o.denominator.1,o.pos]
  have h2 : primeRoot s t ≤ 2 := by
    apply (Real.rpow_le_rpow (div_nonneg ht.le hs.le)
      (show (t.1:ℝ)/s.1 ≤ 2 from (div_le_iff₀ hs).mpr (by linarith))
      (by norm_num : (0:ℝ) ≤ 1/9)).trans
    exact Real.rpow_le_self_of_one_le (by norm_num) (by norm_num)
  refine ⟨h1,by linarith,?_⟩
  have he : (s.2:ℝ)*(primeRoot s t-1) =
      k + (t.2:ℝ)*relativeRootError s t := by
    unfold relativeRootError
    field_simp
    linarith only [o.diff]
  have hδ := (le_abs_self _).trans (o.deviation.trans o.ratio_small)
  have hp := o.pos
  have hu := o.R.u
  apply (mul_le_mul_iff_right₀ qs).mp
  rw [he]
  have cmp := mul_le_mul_of_nonneg_left hδ qt.le
  linarith only [cmp, o.hi,mul_le_mul_of_nonneg_right tu hp.le,
    mul_le_mul_of_nonneg_right sl hp.le,mul_pos hp hu]

theorem elimination :
    |eliminatedPhase T s.1 t.1 k-n| ≤ n * slack ρ U J r := by
  obtain ⟨hs,_,_,qs,_⟩ := o.data o.start
  obtain ⟨ht,_,_,qt,_,th⟩ := o.data o.finish
  have hu := o.R.u
  have hr := o.R.rho
  have rp := o.pos
  have kp := o.pos_k
  have hj := zero_lt_one.trans_le o.S.jp
  have hp := (show 0 < ρ/U^5/10^5 by positivity).trans_le o.fifth_range.1
  have hs₁ : |relativeRootError s t| ≤ 1/2 := o.deviation.trans
    (o.ratio_small.trans (by linarith only [o.short]))
  have hs₂ : |(t.2:ℝ)/k*relativeRootError s t| ≤ 1/2 := by
    rw [abs_mul,abs_of_pos (div_pos qt kp),div_mul_eq_mul_div,div_le_iff₀ kp]
    exact (mul_le_mul th (o.deviation.trans o.ratio_small) (abs_nonneg _)
      (by positivity)).trans (by linarith only [o.lo])
  have hw : |fourth T t-fourth T s+n| ≤ 1/(J:ℝ)^4 := by
    rw [show fourth T t-fourth T s+n = -(fourth T s-fourth T t-n) by ring,abs_neg,one_div]
    exact o.wind
  have err := eliminated_winding_error o.R.t s t hs ht qs qt kp o.diff
    o.root_range.1 hw hs₁ hs₂
  refine err.trans ((elimination_price hu hr hj rp o.short qt.le th o.lo hp.le
    (by norm_num) (by norm_num) (by norm_num) o.top o.deviation o.fifth_range.2).trans ?_)
  have he := mul_le_mul_of_nonneg_right o.winding_range.1
    (show 0 ≤ slack ρ U J r by unfold slack; positivity)
  apply le_trans _ he
  unfold slack Z
  change _ * (ρ*(width ρ U J 5)^2/(U^4*r)) ≤ _
  have hw' : 0 < width ρ U J 5 := by unfold width; positivity
  field_simp
  norm_num

theorem harmonic :
    |((t.1:ℝ)-s.1)-predictedShift T k n s.1| ≤
      shiftConst * ((H:ℝ)*width ρ U J 5^2/r) := by
  obtain ⟨hs,_,sh,_⟩ := o.data o.start
  have ht := (o.data o.finish).1
  have hu := o.R.u
  have hr := o.R.rho
  have rp := o.pos
  have kp := o.pos_k
  have tp := o.R.t
  have np := (show 0 < Z ρ U r/10^6 by unfold Z; positivity).trans_le o.winding_range.1
  obtain ⟨h₁,h₂,h₃⟩ := o.root_range
  obtain ⟨he,he₁,he₂⟩ := normalized_phase tp kp np hs ht h₁
  have sm : slack ρ U J r ≤ 1/2 := by
    unfold slack
    apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (by unfold width; positivity) o.small 2) (by norm_num : (0:ℝ) ≤ 10^31)).trans
    norm_num [thinRatio]
  have est := inverse_ninth_window (sub_nonneg.mpr h₁) h₂
    (by unfold shiftRoot shiftAmplitude; positivity) np hs.le rp
    (by norm_num) (by unfold slack; positivity) sm h₃ he o.elimination
  unfold primeRoot at est
  rw [he₁,he₂] at est
  rw [sub_sub]
  apply est.trans
  unfold slack shiftConst
  have hv : 0 < width ρ U J 5 := by
    have hj := zero_lt_one.trans_le o.S.jp
    unfold width
    positivity
  field_simp
  linarith only [sh,hs]

end Oriented
end GaussCircle.Dual.Pair
