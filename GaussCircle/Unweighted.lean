module

public import GaussCircle.ArcUnweighted
public import GaussCircle.Adjusted

/-! An equivalent form of the moment inputs. Only the zero mask occurs
and the allowed loss is expressed at the physical scale W = H/R. -/
set_option maxHeartbeats 600000
@[expose] public noncomputable section
namespace GaussCircle
namespace Sampling

def UnweightedMoment (o : Order) : Prop :=
  ∀ C c : ℝ, 2 ≤ C → 2 ≤ c → ∀ η : ℝ, 0 < η → ∃ A : ℝ, 0 < A ∧
    ∀ W Y t K L : ℝ, 2 ≤ W → 0 < Y → Y ≤ W^10 →
      1 ≤ t → t ≤ c*W → comparable c K (Y*t/W) → comparable c L (W*t) →
        o.valid W Y → Arc.unweighted o.q K L t C ≤ A*W^η*t*o.factor W Y

theorem Order.factor_pos {W Y : ℝ} (o : Order) (hw : 0 < W) (hy : 0 < Y) :
    0 < o.factor W Y := by
  cases o <;> unfold Order.factor <;> positivity

theorem scales_positive {W Y t K L c : ℝ} (hw : 2 ≤ W) (hy : 0 < Y) (ht : 1 ≤ t)
    (hc : 2 ≤ c) (hk : comparable c K (Y*t/W)) (hl : comparable c L (W*t)) :
    0 < K ∧ 0 < L := by
  have : 0 < W := by linarith
  have : 0 < t := by linarith
  have : 0 < c := by linarith
  exact ⟨lt_of_lt_of_le (by positivity) hk.1, lt_of_lt_of_le (by positivity) hl.1⟩

theorem moment_iff_unweighted (o : Order) : MomentEstimate o ↔ UnweightedMoment o := by
  constructor
  · intro src C c hC hc η he
    obtain ⟨A,ha,h⟩ := src C c hC hc η he
    refine ⟨A*2^η,by positivity,?_⟩
    intro W Y t K L hw hy yu ht tu hk hl valid
    have wp : 0 < W := by linarith
    have est := h (2*W) W Y t K L (by linarith) hw (by linarith) hy yu ht tu hk hl valid
    rw [Real.mul_rpow (by norm_num) wp.le, ← mul_assoc A] at est
    exact (Arc.unweighted_le_norm ..).trans est
  · intro src C c hC hc η he
    obtain ⟨A,ha,h⟩ := src C c hC hc η he
    have cp : 0 < C := by linarith
    refine ⟨C^7*A,by positivity,?_⟩
    intro T W Y t K L _ hw wt hy yu ht tu hk hl valid
    have wp : 0 < W := by linarith
    have tp : 0 < t := by linarith
    obtain ⟨kp,lp⟩ := scales_positive hw hy ht hc hk hl
    have qp : 0 < o.q := lt_of_lt_of_le (by norm_num) o.ge
    have est := h W Y t K L hw hy yu ht tu hk hl valid
    apply (Arc.norm_le_unweighted qp kp lp (by linarith : 1 ≤ C) t).trans
    apply (mul_le_mul_of_nonneg_left est (by positivity : 0 ≤ C^7)).trans
    simp only [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow wp.le wt he.le) (by positivity)) tp.le)
        (o.factor_pos wp hy).le

end Sampling

theorem radius_of_unweighted
    (wa : Dual.Wang.Proposition21)
    (levels : Dual.Longer.ProjectedLevels)
    (gm : Cubic.Moment)
    (std : Standard.Estimate)
    (arcs : Sampling.PointArcs)
    (d12 : Sampling.UnweightedMoment .twelve)
    (d8 : Sampling.UnweightedMoment .eight)
    (d10 : Sampling.UnweightedMoment .ten) : RadiusBound :=
  radius_of_adjusted wa levels gm std arcs
    ((Sampling.moment_iff_unweighted _).mpr d12)
    ((Sampling.moment_iff_unweighted _).mpr d8)
    ((Sampling.moment_iff_unweighted _).mpr d10)

end GaussCircle
