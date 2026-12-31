module

public import GaussCircle.OutsideKeys

/-! Away from a central window the first differences stay uniformly
on one side of the appropriate integer. The two nearby comparison
indices lie in the original clip, even for a truncated window. -/
set_option maxHeartbeats 900000
@[expose] public noncomputable section
namespace GaussCircle.SmallH
open VanDerCorput Finset

def radius {T : ℝ} (b : Block T) (X : ℝ) (q : ℤ) :=
  window T b.p b.m * saddleWeight X q / 4096

def separation {T : ℝ} (b : Block T) :=
  window T b.p b.m / (4194304 * width b)

namespace Middle
variable {T : ℝ} {b : Block T} {X c : ℝ} (d : Middle b X c)
include d

theorem sep_pos : 0 < separation b :=
  div_pos d.vpos (mul_pos (by norm_num) d.wpos)

theorem gap_cost {q : ℤ} (hq : q ∈ frequencies b X c) {a : ℝ}
    (ha : radius b X q ≤ a + 2) : separation b ≤ (width b)⁻¹^2/256 * a := by
  have hw := d.wpos
  have hv := d.vpos
  have h := mul_le_mul_of_nonneg_left (d.weights hq).1 hv.le
  have h' : window T b.p b.m * width b / 16384 ≤ a := by
    unfold radius at ha
    linarith only [h,ha,(le_mul_of_one_le_left hw.le d.vge),d.hw]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h' (by positivity : 0 ≤ (width b)⁻¹^2/256))
  apply le_of_eq
  unfold separation
  field_simp
  norm_num

theorem right_gap {q i : ℤ} (hq : q ∈ frequencies b X c) (hi : i ∈ b.indices)
    (hr : saddlePoint X c q + radius b X q < i) :
    separation b ≤ step (recip X c) i + q := by
  let z := saddlePoint X c q
  let k := ⌈z⌉
  have hq' := (d.freq hq).1
  have hwin : 1 ≤ radius b X q := by
    unfold radius
    linarith [(d.window_params hq).2.1]
  have hk : k ≤ i := Int.ceil_le.mpr (by unfold z; linarith)
  have hk' : (k:ℝ) ≤ i := by exact_mod_cast hk
  have hk₀ : z ≤ k := Int.le_ceil _
  have hk₁ : (k:ℝ) < z+1 := Int.ceil_lt_add_one _
  have hk₂ : k ∈ b.indices := (b.mem_indices k).mpr (b.connected.out
    (d.freq hq).2 ((b.mem_indices i).mp hi) ⟨hk₀,hk'⟩)
  have hz : 0 < 4*z+c := by
    have := d.xpos
    unfold z saddlePoint
    ring_nf
    positivity
  have hsk := (d.slope_step hk₂).2.trans (slope_order hz d.xpos hk₀)
  have he : slope X c z = q := saddle_equation c d.xpos hq'
  have hh := d.gap_cost hq (a := (i:ℝ)-k) (by unfold z at hk₁; linarith)
  linarith only [hh, (d.curvature k hk₂ i hi hk).1,hsk,he]

theorem left_gap {q i : ℤ} (hq : q ∈ frequencies b X c) (hi : i ∈ b.indices)
    (hl : (i:ℝ) < saddlePoint X c q - radius b X q) :
    step (recip X c) i + q ≤ -separation b := by
  let z := saddlePoint X c q
  let k := ⌊z⌋-1
  have hq' := (d.freq hq).1
  have hwin : 1 ≤ radius b X q := by
    unfold radius
    linarith [(d.window_params hq).2.1]
  have hk : i ≤ k := by
    have h : i+1 ≤ ⌊z⌋ := Int.le_floor.mpr (by push_cast; unfold z; linarith)
    omega
  have hk' : (i:ℝ) ≤ k := by exact_mod_cast hk
  have hk₀ : (k:ℝ)+1 ≤ z := by unfold k; push_cast; linarith [Int.floor_le z]
  have hk₁ : z < (k:ℝ)+2 := by unfold k; push_cast; linarith [Int.lt_floor_add_one z]
  have hk₂ : k ∈ b.indices := (b.mem_indices k).mpr (b.connected.out
    ((b.mem_indices i).mp hi) (d.freq hq).2 ⟨hk',by change (k:ℝ) ≤ z; linarith⟩)
  have hden : 0 < 4*((k:ℝ)+1)+c := by linarith [d.den hk₂,b.Mpos]
  have hsk := (slope_order hden d.xpos hk₀).trans (d.slope_step hk₂).1
  have he : slope X c z = q := saddle_equation c d.xpos hq'
  have hh := d.gap_cost hq (a := (k:ℝ)-i) (by unfold z at hk₁; linarith)
  linarith only [hh, (d.curvature i hi k hk₂ hk).1,hsk,he]

end Middle
end GaussCircle.SmallH
