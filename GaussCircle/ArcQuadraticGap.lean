module

public import GaussCircle.ArcQuadratic

/-! Convert an endpoint in the normalized coordinate to the distance
from the corresponding endpoint slope in the original k variable. -/
set_option maxHeartbeats 1400000
@[expose] public noncomputable section
namespace GaussCircle.Arc.Quadratic
open Real

def gap (ℓ u d ω k : ℝ) := ℓ*(√u/√k - ω*√u/(2*(√k)^3) - d)

theorem gap_eq {ℓ X u d ω s x : ℝ} (xp : 0 < X) (hs : |s| ≤ 1/16)
    (hu : √u = d*√X*(1+s/2)) (ho : ω*√u = s*d*X*√X) (hx : 1/2 ≤ x) :
    gap ℓ u d ω (X*x^2) = -(ℓ*d)*w s x * jac s x / x := by
  obtain ⟨hp,_,sp,_⟩ := positive hs hx
  have hsp := Real.sqrt_pos.mpr xp
  have rp : 0 < root s x := Real.sqrt_pos.mpr sp
  rw [gap,ho,hu,sqrt_mul xp.le,sqrt_sq hp.le,w,jac,weight]
  field_simp
  ring_nf
  rw [Real.sq_sqrt xp.le]
  ring

theorem gap_le {ℓ X u d ω s x B : ℝ} (xp : 0 < X) (hs : |s| ≤ 1/16)
    (hu : √u = d*√X*(1+s/2)) (ho : ω*√u = s*d*X*√X) (hx : 1/2 ≤ x)
    (hp : 0 < ℓ*d) (hj : jac s x ≤ B) :
    |gap ℓ u d ω (X*x^2)| ≤ 2*B*(ℓ*d)*|w s x| := by
  obtain ⟨xpos,_,sp,wp⟩ := positive hs hx
  have jp : 0 < jac s x := div_pos wp (sqrt_pos.mpr sp)
  have bp := jp.trans_le hj
  rw [gap_eq xp hs hu ho hx,abs_div,abs_mul,abs_mul,abs_neg,abs_of_pos hp,abs_of_pos jp,
    abs_of_pos xpos,div_le_iff₀ xpos]
  calc
    _ ≤ ℓ*d*|w s x| * B := by gcongr
    _ = 2*B*(ℓ*d)*|w s x| * (1/2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hx (mul_nonneg (mul_nonneg (by positivity) hp.le)
      (abs_nonneg _))

end GaussCircle.Arc.Quadratic
