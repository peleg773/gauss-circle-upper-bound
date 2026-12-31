module

public import GaussCircle.OutsideSlope

/-! Interior slope classes always have a stationary point in the clip.
The two extreme classes are allowed to miss theirs. -/
set_option maxHeartbeats 900000
@[expose] public noncomputable section
namespace GaussCircle.SmallH
open VanDerCorput Real Finset

def classes {T : ℝ} (b : Block T) (X c : ℝ) := b.indices.image (key X c)

def fiber {T : ℝ} (b : Block T) (X c : ℝ) (q : ℤ) :=
  b.indices.filter fun i => key X c i = q

theorem mem_fiber {T : ℝ} {b : Block T} {X c : ℝ} {q i : ℤ} :
    i ∈ fiber b X c q ↔ i ∈ b.indices ∧ key X c i = q := mem_filter

theorem fiber_spec {T : ℝ} {b : Block T} {X c : ℝ} {q i : ℤ} (hi : i ∈ fiber b X c q) :
    -(1/2) < step (recip X c) i + q ∧ step (recip X c) i + q ≤ 1/2 := by
  rw [← (mem_fiber.mp hi).2]
  exact key_spec _ _ _

theorem slope_order {X c x y : ℝ} (hx : 0 < 4*x+c) (hX : 0 < X) (hxy : x ≤ y) :
    slope X c y ≤ slope X c x :=
  div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_left₀ hx.le (by linarith) _)

namespace Middle
variable {T : ℝ} {b : Block T} {X c : ℝ} (d : Middle b X c)
include d

theorem class_count : ((classes b X c).card:ℝ) ≤ 3 * dualLength T b.p b.m := by
  have hn := d.npos
  have hr : (0:ℤ) ≤ ⌊dualLength T b.p b.m+1⌋ := Int.floor_nonneg.mpr (by positivity)
  have hs : classes b X c ⊆ Icc (0:ℤ) ⌊dualLength T b.p b.m+1⌋ := by
    intro q hq
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hq
    exact mem_Icc.mpr ⟨d.key_positive hi,Int.le_floor.mpr (d.key_bound hi)⟩
  refine (Nat.cast_le.mpr (card_le_card hs)).trans ?_
  rw [card_Icc_cast hr]
  push_cast
  linarith [Int.floor_le (dualLength T b.p b.m+1),d.nge]

theorem fiber_consecutive (q : ℤ) : Consecutive (fiber b X c q) := by
  apply (indices_consecutive b).cut
  intro i j k hi hj hk hij hjk h₁ h₂
  exact le_antisymm ((d.key_mono hi hj hij).trans_eq h₁) (h₂ ▸ d.key_mono hj hk hjk)

theorem interior_frequency {q : ℤ} (hq : Interior (classes b X c) q) :
    q ∈ frequencies b X c := by
  obtain ⟨⟨l,hl,hlq⟩,r,hr,hqr⟩ := hq
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hr
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hl
  have hq' := (d.key_positive hj).trans_lt hlq
  have hp : 0 < (q:ℝ) := by exact_mod_cast hq'
  have hx := d.xpos
  have hz : 0 < 4*saddlePoint X c q+c := by
    unfold saddlePoint
    ring_nf
    positivity
  have hz' : slope X c (saddlePoint X c q) = q := saddle_equation c hx hp
  have hlo : (i:ℝ) ≤ saddlePoint X c q := by
    by_contra! h
    have hu := slope_order hz hx h.le
    have hki : (q:ℝ)+1 ≤ key X c i := by exact_mod_cast (show q+1 ≤ key X c i by omega)
    linarith [d.slope_step hi |>.2, (key_spec X c i).2]
  have hhi : saddlePoint X c q ≤ j := by
    by_contra! h
    have hden : 0 < 4*(j:ℝ)+c := by linarith [d.den hj,b.Mpos]
    have hu := slope_order hden hx h.le
    have hkj : (key X c j:ℝ)+1 ≤ q := by exact_mod_cast (show key X c j+1 ≤ q by omega)
    linarith [d.slope_error hj,(key_spec X c j).1]
  exact (mem_frequencies b d.hT d.hx d.hX d.hc q).mpr ⟨hq',
    b.connected.out ((b.mem_indices i).mp hi) ((b.mem_indices j).mp hj) ⟨hlo,hhi⟩⟩

/-- The second derivative test on a single fiber also applies to any
consecutive subinterval, regardless of whether q is a saddle. -/
theorem fiber_second {q : ℤ} {s : Finset ℤ} (hc : Consecutive s) (hs : s ⊆ fiber b X c q) :
    ‖∑ i ∈ s, e (recip X c i)‖ ≤ 50000000 * width b := by
  have hw := d.wpos
  have hL : 1 ≤ 256 * width b ^ 2 := by nlinarith [d.hw]
  have sub : s ⊆ b.indices := fun _ hi => (mem_fiber.mp (hs hi)).1
  refine (second_derivative s hc _ (δ := (width b)⁻¹/16) (A := 262144) (by positivity)
    (by norm_num) hL ?_ ?_).trans ?_
  · intro i hi j hj hij
    have h := (d.curvature i (sub hi) j (sub hj) hij).1
    have hh : (width b)⁻¹^2/256 * ((j:ℝ)-i) ≤ 1 := by
      linarith only [h,(fiber_spec (hs hi)).1,(fiber_spec (hs hj)).2]
    apply (mul_le_mul_iff_of_pos_left (by positivity : 0 < (width b)⁻¹^2/256)).mp
    exact hh.trans_eq (by field_simp)
  · intro i hi j hj hij
    obtain ⟨a,b⟩ := d.curvature i (sub hi) j (sub hj) hij
    constructor <;> linarith
  · rw [inv_div, div_inv_eq_mul]
    field_simp
    linarith

end Middle
end GaussCircle.SmallH
