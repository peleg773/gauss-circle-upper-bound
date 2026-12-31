module

public import GaussCircle.Dual.HighWindow

/-! Uniform bounds for the slope on the half-line starting at H and for
the positive stationary frequencies in the transformation window. -/
@[expose] public noncomputable section
namespace GaussCircle.Dual.Pair.High
open Real Finset MonomialSpacing

theorem Good.slope {T ρ U r x : ℝ} {H q i v : ℕ} {p : Row}
    (g : Good T ρ U r H q i) (hp : p ∈ rectangle (Z ρ U r) (U*r))
    (hv : v ∈ frequencies q i) (xl : (H:ℝ) ≤ x) :
    0 ≤ (v:ℝ)*harmonicSlope T p.2 p.1 x ∧
    (v:ℝ)*harmonicSlope T p.2 p.1 x ≤ 10^7*r*(2:ℝ)^i := by
  have rp := g.rp
  have xp := g.hp.trans_le xl
  have root : 0 ≤ shiftRoot T p.2 p.1 := by
    have tp := g.t
    have kp : 0 < (p.2:ℝ) := Int.cast_pos.mpr (mem_rectangle.mp hp).2.1
    unfold shiftRoot shiftAmplitude
    positivity
  let y := shiftRoot T p.2 p.1 / x^(1/9:ℝ)
  have yn : 0 ≤ y := by unfold y; positivity
  have yu : y ≤ 10^4*r := by
    apply le_trans _ ((g.window hp).ratio_bounds le_rfl (by linarith only [g.hp])).2
    exact div_le_div_of_nonneg_left root (Real.rpow_pos_of_pos g.hp _)
      (Real.rpow_le_rpow g.hp.le xl (by norm_num))
  have base : 1+y ≤ 2 := by linarith only [yu,g.small]
  have series : (∑ j ∈ range 8, (1+y)^j) ≤ 255 := by
    calc
      _ ≤ ∑ j ∈ range 8, (2:ℝ)^j :=
        sum_le_sum fun j _ => pow_le_pow_left₀ (by positivity) base j
      _ = 255 := by norm_num [sum_range_succ]
  have vu : (v:ℝ) ≤ 2*(2:ℝ)^i := by exact_mod_cast (range_frequency hv).2.le
  have eq : harmonicSlope T p.2 p.1 x = (∑ j ∈ range 8, (1+y)^j)*y := by
    change (1+y)^8-1 = _
    rw [← geom_sum_mul, add_sub_cancel_left]
  rw [eq]
  refine ⟨by positivity, ?_⟩
  calc
    _ ≤ 2*(2:ℝ)^i*(255*(10^4*r)) := by gcongr
    _ ≤ _ := by linarith only [show 0 ≤ r*(2:ℝ)^i by positivity]

theorem Good.stationary_bound {T ρ U r : ℝ} {H q i v : ℕ} {p : Row}
    (g : Good T ρ U r H q i) (hp : p ∈ rectangle (Z ρ U r) (U*r))
    (hv : v ∈ frequencies q i) {t : ℕ} (ht : 0 < t)
    (l : (H:ℝ) ≤ saddle T p (v,t)) (u : saddle T p (v,t) < 2*H) :
    (t:ℝ) ≤ 10^7*r*(2:ℝ)^i := by
  have rp := g.rp
  have ht' := (mem_Icc.mp (mem_filter.mp (g.support hp hv ht l u)).1).2
  exact (Nat.cast_le.mpr ht').trans (Nat.floor_le (by positivity))

end GaussCircle.Dual.Pair.High
