module

public import GaussCircle.Unweighted
public import GaussCircle.ArcRowPrefix

/-! Length comparisons and the normalized third transformation error
in the tenth moment sampling range. -/
@[expose] public noncomputable section
namespace GaussCircle.Sampling
open Real

theorem third_lengths {W Y t K L c : ℝ} (hw : 2 ≤ W) (hy : 0 < Y) (ht : 1 ≤ t)
    (tu : t ≤ c*W) (hc : 2 ≤ c) (hk : comparable c K (Y*t/W)) (hl : comparable c L (W*t))
    (valid : Order.ten.valid W Y) : t^2 ≤ c^2*L ∧ L ≤ c^2*K ∧ L ≤ c^2*W^2 := by
  have wp : 0 < W := by linarith
  have cp : 0 < c := by linarith
  have tp := zero_lt_one.trans_le ht
  have wy : W^2 ≤ Y := by
    have lw := log_pos (show 1 < W by linarith)
    change 0.434 ≤ log Y/(6*log W) ∧ log Y/(6*log W) ≤ 0.62 at valid
    apply (log_le_log_iff (by positivity) hy).mp
    rw [log_pow]
    push_cast
    linarith only [lw, (le_div_iff₀ (by positivity)).mp valid.1]
  have wk : W*t ≤ Y*t/W := by
    rw [le_div_iff₀ wp]
    linarith only [mul_le_mul_of_nonneg_right wy tp.le]
  refine ⟨?_, hl.2.trans ?_, hl.2.trans ?_⟩
  · linarith only [mul_le_mul_of_nonneg_right tu tp.le,
      mul_le_mul_of_nonneg_left ((div_le_iff₀ cp).mp hl.1) cp.le]
  · linarith only [mul_le_mul_of_nonneg_left (wk.trans ((div_le_iff₀ cp).mp hk.1)) cp.le]
  · linarith only [mul_le_mul_of_nonneg_left tu (mul_pos cp wp).le]

theorem third_remainder {c η : ℝ} (hc : 2 ≤ c) (he : 0 < η) :
    ∃ E : ℝ, 0 < E ∧ ∀ T K L t : ℝ, 4 ≤ T → 0 < K → 0 < L → 1 ≤ t → L ≤ c^2*K → L ≤ c^2*T^2 →
      Arc.Third.remainder K L t ≤ E*T^η*t := by
  have cp : 0 < c := by linarith
  have lc := log_nonneg (show 1 ≤ 2+c^2 by linarith [sq_nonneg c])
  let C := log (2+c^2) + 2/η
  have hp : 0 < C := by unfold C; positivity
  refine ⟨1+c*C, by positivity, ?_⟩
  intro T K L t hT kp lp ht lk lt
  have hT' : 1 ≤ T := by linarith
  have tp := zero_lt_one.trans_le hT'
  have one := one_le_rpow hT' he.le
  have hs : √(L/K) ≤ c := sqrt_le_iff.mpr ⟨cp.le, (div_le_iff₀ kp).mpr lk⟩
  have hl : log (2+L) ≤ C*T^η := by
    have hu : 2+L ≤ (2+c^2)*T^2 := by
      linarith only [lt, one_le_pow₀ hT' (n := 2)]
    have hm := log_le_log (by positivity) hu
    rw [log_mul (by positivity) (by positivity), log_pow] at hm
    push_cast at hm
    calc
      _ ≤ log (2+c^2)*T^η + 2*(T^η/η) := by
        linarith only [hm, le_mul_of_one_le_right lc one, log_le_rpow_div tp.le he]
      _ = C*T^η := by unfold C; ring
  unfold Arc.Third.remainder
  calc
    _ ≤ T^η*t + c*(C*T^η) :=
      add_le_add (le_mul_of_one_le_left (by linarith) one)
        (mul_le_mul hs hl (log_nonneg (by linarith)) cp.le)
    _ ≤ T^η*t + c*(C*T^η)*t := by
      exact add_le_add le_rfl (le_mul_of_one_le_right (by positivity) ht)
    _ = _ := by ring

end GaussCircle.Sampling
