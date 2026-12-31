module

public import GaussCircle.SmallHWindows
public import GaussCircle.VanDerCorputQuadrature

/-! Scale relations and endpoint handling for the middle range. -/
@[expose] public noncomputable section
namespace GaussCircle.SmallH
open VanDerCorput Real Finset

def Interior (s : Finset ℤ) (q : ℤ) : Prop := (∃ l ∈ s, l < q) ∧ (∃ r ∈ s, q < r)

/-- At most two exceptional summands need an endpoint estimate. -/
theorem endpoint_bound (s : Finset ℤ) (z : ℤ → ℂ) {B C : ℝ}
    (hb : 0 ≤ B) (hc : 0 ≤ C)
    (hint : ∀ q ∈ s, Interior s q → ‖z q‖ ≤ B) (hend : ∀ q ∈ s, ‖z q‖ ≤ C) :
    ‖∑ q ∈ s, z q‖ ≤ s.card * B + 2*C := by
  rcases s.eq_empty_or_nonempty with rfl | hn
  · simp only [sum_empty, norm_zero, card_empty, Nat.cast_zero, zero_mul, zero_add]; positivity
  let p := fun q => if s.min' hn = q then C else 0
  let u := fun q => if s.max' hn = q then C else 0
  have he (q) (hq : q ∈ s) : ‖z q‖ ≤ B + p q + u q := by
    by_cases hl : s.min' hn = q
    · simp only [p, u, ite_eq_left hl]
      split <;> linarith [hend q hq]
    by_cases hr : s.max' hn = q
    · simp only [p, u, ite_eq_left hr, ite_eq_right hl]
      linarith [hend q hq]
    have hi := hint q hq ⟨⟨_,min'_mem _ hn,lt_of_le_of_ne (min'_le _ _ hq) hl⟩,
      ⟨_,max'_mem _ hn,lt_of_le_of_ne (le_max' _ _ hq) (Ne.symm hr)⟩⟩
    simpa [p,u,hl,hr] using hi
  refine (norm_sum_le_of_le _ he).trans_eq ?_
  have hp : ∑ q ∈ s, p q = C := sum_ite_eq_of_mem _ _ (fun _ => C) (min'_mem _ hn)
  have hu : ∑ q ∈ s, u q = C := sum_ite_eq_of_mem _ _ (fun _ => C) (max'_mem _ hn)
  rw [sum_add_distrib, sum_add_distrib, hp, hu, sum_const, nsmul_eq_mul]
  ring

variable {T : ℝ} {b : Block T} {X c : ℝ}

def width (b : Block T) := T ^ (b.m-b.p/2)
def budget (b : Block T) := T ^ (b.p/2-windowPower b.p b.m)

theorem budget_le (ht : 1 ≤ T) (a : ℝ) (hn : b.p-b.m ≤ a) (hw : (b.p+b.m)/4 ≤ a) :
    budget b ≤ T^a := by
  apply Real.rpow_le_rpow_of_exponent_le ht
  apply sub_le_comm.mp
  exact le_min (by linarith) (by linarith)

/-- The case of smaller width follows from the second derivative test. -/
structure Middle (b : Block T) (X c : ℝ) : Prop where
  hT : 4 ≤ T
  h₁ : b.m ≤ b.p
  h₂ : b.p ≤ 2*b.m
  hx : b.H*T ≤ X
  hX : X ≤ 2*(b.H*T)
  hc : |c| ≤ 1
  hw : 65536 ≤ width b

namespace Middle
variable (d : Middle b X c)
include d

theorem hpos : 0 < T := by linarith [d.hT]
theorem hbase : 1 ≤ T := by linarith [d.hT]
theorem xpos : 0 < X := by
  have ht := d.hpos
  have hh : 0 < b.H := by linarith [b.Hge]
  exact (by positivity : 0 < b.H*T).trans_le d.hx
theorem wpos : 0 < width b := by linarith [d.hw]
theorem vge : 1 ≤ window T b.p b.m := Real.one_le_rpow d.hbase
  (le_min (by linarith [d.h₂]) (by linarith [d.h₁]))
theorem vpos : 0 < window T b.p b.m := by linarith [d.vge]
theorem vle : window T b.p b.m ≤ width b :=
  Real.rpow_le_rpow_of_exponent_le d.hbase (min_le_left _ _)
theorem nge : 1 ≤ dualLength T b.p b.m :=
  Real.one_le_rpow d.hbase (by linarith [d.h₁,d.h₂])
theorem npos : 0 < dualLength T b.p b.m := by linarith [d.nge]
theorem wle : width b ≤ budget b :=
  Real.rpow_le_rpow_of_exponent_le d.hbase
    (by linarith [d.h₁,show windowPower b.p b.m ≤ (b.p-b.m)/4 from min_le_right _ _])
theorem nle : dualLength T b.p b.m ≤ budget b :=
  Real.rpow_le_rpow_of_exponent_le d.hbase
    (by linarith [show windowPower b.p b.m ≤ b.m-b.p/2 from min_le_left _ _])
theorem normal : dualLength T b.p b.m * width b / window T b.p b.m = budget b := by
  unfold dualLength width window budget
  rw [← rpow_add d.hpos, ← rpow_sub d.hpos]
  congr 1
  ring
theorem scale : dualLength T b.p b.m * width b ^ 2 = b.M := by
  unfold dualLength width
  rw [M_eq b d.hT, ← rpow_mul_natCast d.hpos.le, ← rpow_add d.hpos]
  congr 1
  push_cast
  ring
theorem height : dualLength T b.p b.m * b.M^2 = b.H*T := by
  rw [dualLength_eq b d.hT, div_mul_cancel₀ _ (pow_ne_zero 2 b.Mpos.ne')]

theorem freq {q : ℤ} (hq : q ∈ frequencies b X c) :
    0 < (q : ℝ) ∧ saddlePoint X c q ∈ b.interval := by
  obtain ⟨hp,hs⟩ := (mem_frequencies b d.hT d.hx d.hX d.hc _).mp hq
  exact ⟨by exact_mod_cast hp,hs⟩

theorem weights {q : ℤ} (hq : q ∈ frequencies b X c) :
    width b / 2 ≤ saddleWeight X q ∧ saddleWeight X q ≤ 32 * width b := by
  obtain ⟨hp,hs⟩ := d.freq hq
  have hq' : 0 < q := by exact_mod_cast hp
  obtain ⟨hl,hu⟩ := saddle_range b d.hT d.hx d.hX d.hc hq' hs
  refine ⟨?_, saddleWeight_le d.hbase (by rw [← HT_eq b d.hT]; exact d.hx)
    (by rw [← HT_eq b d.hT]; exact d.hX) q hl⟩
  have hx := d.xpos
  have hw : 0 < saddleWeight X q := by unfold saddleWeight; positivity
  apply le_of_sq_le_sq _ hw.le
  apply (mul_le_mul_iff_of_pos_left hp).mp
  have hh := mul_le_mul_of_nonneg_right hu (sq_nonneg (width b))
  rw [d.scale] at hh
  linarith only [hh, weight_sq c hx hp, (b.inside hs).1, (abs_le.mp d.hc).1, M_ge b d.hT]

theorem window_params {q : ℤ} (hq : q ∈ frequencies b X c) :
    8 ≤ saddleWeight X q ∧ 1 ≤ window T b.p b.m / 4096 * saddleWeight X q ∧
      window T b.p b.m / 4096 ≤ saddleWeight X q / 64 := by
  have hw := (d.weights hq).1
  have hp : 8 ≤ saddleWeight X q := by linarith [d.hw]
  exact ⟨hp, by nlinarith [d.hw, d.vge], by linarith [d.vle,d.wpos]⟩

theorem window_eq {q : ℤ} (hq : q ∈ frequencies b X c)
    (hint : Interior (frequencies b X c) q) :
    central b X c q = fullWindow (saddlePoint X c q) (saddleWeight X q) (window T b.p b.m/4096) := by
  obtain ⟨⟨l,hl,hlq⟩,⟨r,hr,hqr⟩⟩ := hint
  have sep (k : ℤ) (hk : k ∈ frequencies b X c) (h : k ≠ q) :
      window T b.p b.m * saddleWeight X q / 4096 < |saddlePoint X c k - saddlePoint X c q| := by
    by_contra! h'
    have a := close_real b d.hT d.hx d.hX d.hc hq (d.freq hk).2 h'
    rw [saddle_equation c d.xpos (d.freq hk).1] at a
    have b₁ : k < q+1 := by exact_mod_cast (show (k : ℝ) < q+1 by linarith [(abs_le.mp a).1])
    have b₂ : q < k+1 := by exact_mod_cast (show (q : ℝ) < k+1 by linarith [(abs_le.mp a).2])
    omega
  have left : saddlePoint X c r ≤ saddlePoint X c q := by
    have := (d.freq hq).1
    have := d.xpos
    unfold saddlePoint
    gcongr
  have right : saddlePoint X c q ≤ saddlePoint X c l := by
    have := (d.freq hl).1
    have := d.xpos
    unfold saddlePoint
    gcongr
  have hleft := sep r hr hqr.ne'
  have hright := sep l hl hlq.ne
  rw [abs_of_nonpos (sub_nonpos.mpr left)] at hleft
  rw [abs_of_nonneg (sub_nonneg.mpr right)] at hright
  ext i
  rw [mem_fullWindow, central, mem_filter, div_mul_eq_mul_div]
  refine ⟨And.right, fun hi => ⟨(b.mem_indices i).mpr ?_,hi⟩⟩
  exact b.connected.out (d.freq hr).2 (d.freq hl).2
    ⟨by linarith [(abs_le.mp hi).1], by linarith [(abs_le.mp hi).2]⟩

end Middle
end GaussCircle.SmallH
