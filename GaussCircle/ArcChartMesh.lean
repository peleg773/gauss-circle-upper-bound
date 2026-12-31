module

public import GaussCircle.ArcPartition
public import GaussCircle.ArcRowLengths
public import GaussCircle.ArcTorus

/-! Subdivide the first physical period. The normalized widths b
satisfy n b = t², including rounding in the number of intervals. -/
set_option maxHeartbeats 1300000
@[expose] public noncomputable section
namespace GaussCircle.Arc.Horizontal
open Real Grid Sampling

theorem cover_period {C t : ℝ} (hc : 2 ≤ C) (ht : 1 ≤ t) :
    ∃ (n : ℕ) (b : ℝ) (a : Fin n → ℝ), 0 < n ∧ (n:ℝ)*b = t^2 ∧
      1/(8*C^2) ≤ b ∧ b ≤ 1/(4*C^2) ∧
      (∀ j, 0 ≤ a j ∧ a j+b/t^2 ≤ 1) ∧
      ∀ v ∈ Period, ∃ j, a j ≤ v ∧ v ≤ a j+b/t^2 := by
  have cp : 0 < C := by linarith
  have tp := zero_lt_one.trans_le ht
  let n := ⌈4*C^2*t^2⌉₊
  have le : 4*C^2*t^2 ≤ n := Nat.le_ceil _
  have np : 0 < (n:ℝ) := lt_of_lt_of_le (by positivity) le
  have hn : 0 < n := Nat.cast_pos.mp np
  have hu : (n:ℝ) ≤ 8*C^2*t^2 := by
    have one : 1 ≤ C^2*t^2 := one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ (by linarith)) (one_le_pow₀ ht)
    linarith only [one,Nat.ceil_lt_add_one (show 0 ≤ 4*C^2*t^2 by positivity)]
  let b := t^2/n
  have e (j : Fin n) : left 0 1 j+b/t^2 = right 0 1 j := by
    unfold right b step
    field_simp
    ring
  refine ⟨n,b,left 0 1,hn,mul_div_cancel₀ _ np.ne',?_,?_,?_,?_⟩
  · unfold b
    rw [div_le_div_iff₀ (by positivity) np]
    linarith only [hu]
  · unfold b
    rw [div_le_div_iff₀ np (by positivity)]
    linarith only [le]
  · intro j
    have pos := step_pos (show (0:ℝ) < 1 by norm_num) hn
    have hj : (j.val:ℝ)+1 ≤ n := by exact_mod_cast j.isLt
    rw [e]
    unfold right left
    refine ⟨by positivity,?_⟩
    linarith only [mul_le_mul_of_nonneg_right hj pos.le,finish (0:ℝ) 1 hn]
  · intro v hv
    obtain ⟨j,hj⟩ := slot_cover zero_lt_one hn hv
    obtain ⟨s,r,_⟩ := (mem_slot v j).mp hj
    exact ⟨j,s,by rw [e]; exact r⟩

theorem product_scale {W Y K L t c : ℝ} (hw : 2 ≤ W) (hy : 0 < Y) (ht : 1 ≤ t)
    (hc : 2 ≤ c) (hk : comparable c K (Y*t/W)) (hl : comparable c L (W*t)) :
    Y*t^2 ≤ c^2*(K*L) ∧ K*L ≤ c^2*(Y*t^2) := by
  have cp : 0 < c := by linarith
  have wp : 0 < W := by linarith
  have tp := zero_lt_one.trans_le ht
  obtain ⟨kp,lp⟩ := scales_positive hw hy ht hc hk hl
  have e : Y*t/W*(W*t) = Y*t^2 := by field_simp
  rw [← e]
  constructor
  · have h := mul_le_mul ((div_le_iff₀ cp).mp hk.1) ((div_le_iff₀ cp).mp hl.1)
      (by positivity) (by positivity)
    exact h.trans_eq (by ring)
  · exact (mul_le_mul hk.2 hl.2 lp.le (by positivity)).trans_eq (by ring)

end GaussCircle.Arc.Horizontal
