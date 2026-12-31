module

public import GaussCircle.Dual.HighModes
public import GaussCircle.Dual.Poisson.Sharp

/-! Sharp Poisson summation on the original harmonic interval of [C, (4.12)].
The derivative and sign conditions are verified beyond the upper
endpoint as required by the smoothing argument. -/
set_option maxHeartbeats 1400000
@[expose] public noncomputable section
namespace GaussCircle.Dual.Pair.High
open Real Finset MonomialSpacing

variable {T ρ U r : ℝ} {H q i v : ℕ} {p : Row}

theorem Good.poisson (g : Good T ρ U r H q i)
    (hp : p ∈ rectangle (Z ρ U r) (U*r)) (hv : v ∈ frequencies q i) :
    ‖original T H p v - ∑ n ∈ modes r i, mode T H p v n‖ ≤
      2 + 64*(1+log (2+extent r i)) := by
  have hh : (H:ℤ) < 2*H := by
    have : 0 < H := Nat.cast_pos.mp g.hp
    omega
  have dn := zero_le_one.trans g.extent_one
  have above {x : ℝ} (h : x ∈ Set.Icc (((H:ℤ):ℝ)+1/4) (((2*H:ℤ):ℝ)+3/4)) : (H:ℝ) ≤ x := by
    have l := h.1
    push_cast at l
    linarith
  have h := Poisson.vanDerCorput_poisson_sharp (f:=rowPhase T p v) (f':=rowSlope T p v)
    (f'':=bend T p v) hh dn
    (fun x hx => (phase_jet T p v (g.hp.trans_le (by simpa using hx.1 : (H:ℝ) ≤ x))).continuousAt.continuousWithinAt)
    (fun _ hx => phase_jet T p v (g.hp.trans_le (above hx)))
    (fun _ hx => slope_jet T p v (g.hp.trans_le (above hx)))
    (fun _ hx => (bend_cont T p v (g.hp.trans_le (above hx))).continuousWithinAt)
    (Or.inr (fun _ hx => g.bend_nonpos hp (above hx)))
    (fun _ hx => g.slope hp hv (above hx))
  simp only [Int.floor_zero,zero_sub,sub_zero,Int.cast_natCast,Int.cast_mul,Int.cast_ofNat] at h
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add (row_convention T H p v) h)

end GaussCircle.Dual.Pair.High
