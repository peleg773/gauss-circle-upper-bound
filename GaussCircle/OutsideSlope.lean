module

public import GaussCircle.SmallHCore

/-! Partition the part away from the stationary points by the nearest
integer to the negative first difference. -/
set_option maxHeartbeats 900000
@[expose] public noncomputable section
namespace GaussCircle.SmallH
open VanDerCorput Real Finset

def recip (X c : ℝ) (i : ℤ) := X / (4*i+c)
def slope (X c x : ℝ) := 4*X / (4*x+c)^2
def key (X c : ℝ) (i : ℤ) := ⌊-step (recip X c) i + 1/2⌋

theorem key_spec (X c : ℝ) (i : ℤ) :
    -(1/2) < step (recip X c) i + key X c i ∧ step (recip X c) i + key X c i ≤ 1/2 := by
  unfold key
  constructor <;> linarith [Int.floor_le (-step (recip X c) i + 1/2),
    Int.lt_floor_add_one (-step (recip X c) i + 1/2)]

namespace Middle
variable {T : ℝ} {b : Block T} {X c : ℝ} (d : Middle b X c)
include d

theorem curvature : Curved b.indices (recip X c) (width b)⁻¹ := by
  have hw := d.wpos
  have hn := d.npos
  have ht := d.hpos
  have hh : 0 < b.H := by linarith [b.Hge]
  have he : ((width b)⁻¹)^2 = b.H*T/b.M^3 := by
    rw [← d.height, ← d.scale]
    field_simp
  unfold recip
  simpa only [add_zero] using
    curved_reciprocal (M_ge b d.hT) d.hc (indices_inside b) (by positivity)
      d.hx d.hX he 0

theorem increasing {i j : ℤ} (hi : i ∈ b.indices) (hj : j ∈ b.indices) (hij : i ≤ j) :
    step (recip X c) i ≤ step (recip X c) j := by
  have h : 0 ≤ (j:ℝ)-i := sub_nonneg.mpr (by exact_mod_cast hij)
  exact sub_nonneg.mp (le_trans (by positivity) (d.curvature i hi j hj hij).1)

theorem key_mono {i j : ℤ} (hi : i ∈ b.indices) (hj : j ∈ b.indices) (hij : i ≤ j) :
    key X c j ≤ key X c i :=
  Int.floor_mono (add_le_add_left (neg_le_neg (d.increasing hi hj hij)) _)

theorem den {i : ℤ} (hi : i ∈ b.indices) : 3*b.M ≤ 4*(i:ℝ)+c := by
  linarith [(indices_inside b i hi).1,(abs_le.mp d.hc).1,M_ge b d.hT]

theorem step_formula {i : ℤ} (hi : i ∈ b.indices) :
    -step (recip X c) i = 4*X / ((4*i+c)*(4*i+c+4)) := by
  have h : 0 < 4*(i:ℝ)+c := by linarith [d.den hi,b.Mpos]
  unfold step recip
  rw [Int.cast_add, Int.cast_one, show 4*((i:ℝ)+1)+c = 4*i+c+4 by ring]
  field_simp
  ring

theorem slope_step {i : ℤ} (hi : i ∈ b.indices) :
    slope X c (i+1) ≤ -step (recip X c) i ∧ -step (recip X c) i ≤ slope X c i := by
  have h : 0 < 4*(i:ℝ)+c := by linarith [d.den hi,b.Mpos]
  have hx := d.xpos
  have hpHT := d.xpos.trans_le d.hX
  rw [d.step_formula hi, slope, slope, show 4*((i:ℝ)+1)+c = 4*i+c+4 by ring]
  constructor <;> apply div_le_div_of_nonneg_left (by positivity) (by positivity) <;> nlinarith

theorem slope_error {i : ℤ} (hi : i ∈ b.indices) :
    slope X c i + step (recip X c) i ≤ 1/16 := by
  let y := 4*(i:ℝ)+c
  have hm := b.Mpos
  have hy : 3*b.M ≤ y := d.den hi
  have hp : 0 < y := by linarith
  have hn := d.npos
  have hw := d.wpos
  have hx := d.xpos
  have hpHT := d.xpos.trans_le d.hX
  rw [← sub_neg_eq_add, d.step_formula hi]
  change 4*X/y^2 - 4*X/(y*(y+4)) ≤ _
  calc
    _ = 16*X/(y^2*(y+4)) := by field_simp; ring
    _ ≤ 16*(2*(b.H*T))/((3*b.M)^2*(3*b.M)) := by
      have hy' : 3*b.M ≤ y+4 := by linarith
      have := d.hX
      gcongr
    _ = 32/(27*width b^2) := by rw [← d.height, ← d.scale]; field_simp; norm_num
    _ ≤ _ := (div_le_iff₀ (by positivity)).mpr (by nlinarith [d.hw])

theorem key_central {q i : ℤ} (hq : q ∈ frequencies b X c) (hi : i ∈ central b X c q) :
    key X c i = q := by
  have hi' := (mem_filter.mp hi).1
  have h : |(q:ℝ)-slope X c i| ≤ 1/16 :=
    close_to_slope b d.hT d.h₂ d.hx d.hX d.hc hq hi
  apply Int.floor_eq_iff.mpr
  constructor <;> linarith [(abs_le.mp h).1,(abs_le.mp h).2,d.slope_error hi',(d.slope_step hi').2]

theorem key_positive {i : ℤ} (hi : i ∈ b.indices) : 0 ≤ key X c i := by
  apply Int.floor_nonneg.mpr
  have hx := d.xpos
  have hpHT := d.xpos.trans_le d.hX
  have hy : 0 < 4*(i:ℝ)+c := by linarith [d.den hi,b.Mpos]
  rw [d.step_formula hi]
  positivity

theorem key_bound {i : ℤ} (hi : i ∈ b.indices) :
    (key X c i : ℝ) ≤ dualLength T b.p b.m + 1 := by
  have hm := b.Mpos
  have hx := d.xpos
  have hpHT := d.xpos.trans_le d.hX
  have hy := d.den hi
  have hn := d.npos
  have h : slope X c i ≤ dualLength T b.p b.m := by
    calc
      _ ≤ 4*(2*(b.H*T))/(3*b.M)^2 := by
        have := d.hX
        unfold slope
        gcongr
      _ ≤ _ := by rw [← d.height]; field_simp; linarith
  linarith [(key_spec X c i).2,(d.slope_step hi).2]

end Middle
end GaussCircle.SmallH
