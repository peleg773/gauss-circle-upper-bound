module

public import GaussCircle.Dual.HighModeTest
public import GaussCircle.Dual.HighEndpoints

/-! The only modes requiring a stationary expansion are strictly inside
the slope interval and at least one unit from both endpoint slopes. -/
set_option maxHeartbeats 1400000
@[expose] public noncomputable section
namespace GaussCircle.Dual.Pair.High
open Real Finset CommonPrime MonomialSpacing

variable {T ρ U r : ℝ} {H q i v : ℕ} {p : Row}

def interiorMode (T : ℝ) (H : ℕ) (p : Row) (v : ℕ) (n : ℤ) :=
  1 < rowSlope T p v H - n ∧ 1 < (n:ℝ) - rowSlope T p v (2*H)

def cost (T : ℝ) (H : ℕ) (p : Row) (v : ℕ) (W : ℝ) (n : ℤ) :=
  endpoint W (rowSlope T p v H - n) + endpoint W (rowSlope T p v (2*H) - n)

theorem endpoint_nonneg {W : ℝ} (h : 1 ≤ W) (x : ℝ) : 0 ≤ endpoint W x := by
  unfold endpoint
  split
  · linarith
  · positivity

namespace Good
variable (g : Good T ρ U r H q i) (hp : p ∈ rectangle (Z ρ U r) (U*r))
  (hv : v ∈ frequencies q i)
include g hp

theorem slope_anti : AntitoneOn (rowSlope T p v) (Set.Icc (H:ℝ) (2*H)) := by
  have d (x : ℝ) (h : x ∈ Set.Icc (H:ℝ) (2*H)) :=
    slope_jet T p v (g.hp.trans_le h.1)
  refine antitoneOn_of_deriv_nonpos (convex_Icc ..)
    (fun x h => (d x h).continuousAt.continuousWithinAt)
    (fun x h => (d x (interior_subset h)).differentiableAt.differentiableWithinAt) ?_
  intro x h
  rw [(d x (interior_subset h)).deriv]
  exact g.bend_nonpos hp (interior_subset h).1

include hv
theorem response_bound (n : ℤ) : ‖response T H p v n‖ ≤ 100*scaleW H r i := by
  have nn := zero_le_one.trans g.one_le_scaleW
  unfold response term
  dsimp only
  split
  · split
    · rename_i h
      rw [norm_mul,osc_norm,one_mul,norm_mul,osc_norm,mul_one,Complex.norm_real,
        Real.norm_of_nonneg (by positivity),← g.scale_eq]
      exact inv_anti₀ (sqrt_pos.mpr g.scaleK_pos) (sqrt_le_sqrt (g.scale_le hp hv ⟨h.1,h.2.le⟩))
    · simp only [mul_zero,norm_zero]; positivity
  · rw [norm_zero]; positivity

theorem response_zero (n : ℤ)
    (out : (n:ℝ) < rowSlope T p v (2*H) ∨ rowSlope T p v H < n) :
    response T H p v n = 0 := by
  unfold response
  split
  · rename_i hn
    unfold term
    dsimp only
    rw [ite_eq_right (fun h => ?_),mul_zero]
    let x := saddle T p (v,n.toNat)
    have hx : x ∈ Set.Icc (H:ℝ) (2*H) := ⟨h.1,h.2.le⟩
    have kp := Int.cast_pos (R:=ℝ) |>.mpr (mem_rectangle.mp hp).2.1
    have np := Int.cast_pos (R:=ℝ) |>.mpr (mem_rectangle.mp hp).1.1
    have vp : 0 < (v:ℝ) := Nat.cast_pos.mpr ((pow_pos (by decide) i).trans_le (range_frequency hv).1)
    have tp : 0 < (n.toNat:ℝ) := Nat.cast_pos.mpr (by omega)
    have eq : rowSlope T p v x = (n:ℝ) := by
      unfold rowSlope x saddle
      rw [stationaryPoint_slope g.t kp np vp tp]
      exact_mod_cast Int.toNat_of_nonneg hn.le
    have hh := hx.1.trans hx.2
    rcases out with l|u
    · exact (not_lt_of_ge (g.slope_anti hp hx ⟨hh,le_rfl⟩ hx.2)) (eq ▸ l)
    · exact (not_lt_of_ge (g.slope_anti hp ⟨le_rfl,hh⟩ hx hx.1)) (eq ▸ u)
  · rfl

theorem outer_error (n : ℤ) (out : ¬ interiorMode T H p v n) :
    ‖mode T H p v n - response T H p v n‖ ≤ 900*cost T H p v (scaleW H r i) n := by
  let a := rowSlope T p v H - n
  let b := rowSlope T p v (2*H) - n
  let W := scaleW H r i
  have ca : 0 ≤ endpoint W a := endpoint_nonneg g.one_le_scaleW _
  have cb : 0 ≤ endpoint W b := endpoint_nonneg g.one_le_scaleW _
  change _ ≤ 900*(endpoint W a + endpoint W b)
  have near := (norm_sub_le ..).trans (add_le_add (g.mode_second hp hv n) (g.response_bound hp hv n))
  change _ ≤ 800*W+100*W at near
  by_cases ha : |a| ≤ 1
  · rw [show endpoint W a = W from ite_eq_left ha]
    linarith only [near,cb]
  by_cases hb : |b| ≤ 1
  · rw [show endpoint W b = W from ite_eq_left hb]
    linarith only [near,ca]
  have A := not_le.mp ha
  have B := not_le.mp hb
  have hh : (H:ℝ) ≤ 2*H := by linarith only [g.hp]
  by_cases l : a < 0
  · rw [g.response_zero hp hv n (Or.inr (sub_neg.mp l)),sub_zero]
    have h := g.mode_first (v:=v) hp n (by linarith : 0 < |a|) (by
      intro x hx
      rw [abs_of_neg l]
      apply le_trans _ (neg_le_abs _)
      exact neg_le_neg (sub_le_sub (g.slope_anti hp ⟨le_rfl,hh⟩ hx hx.1) le_rfl))
    have e : endpoint W a = 1/|a| := ite_eq_right ha
    rw [div_eq_mul_inv] at h e
    linarith only [ca,cb,h,e]
  have u : 0 < b := by
    by_contra! bad
    rw [abs_of_nonneg (not_lt.mp l)] at A
    rw [abs_of_nonpos bad] at B
    apply out
    exact ⟨A,by unfold b at B; linarith only [B]⟩
  rw [g.response_zero hp hv n (Or.inl (sub_pos.mp u)),sub_zero]
  have h := g.mode_first (v:=v) hp n (by linarith : 0 < |b|) (by
    intro x hx
    rw [abs_of_pos u]
    exact (sub_le_sub (g.slope_anti hp hx ⟨hh,le_rfl⟩ hx.2) (le_refl (n:ℝ))).trans (le_abs_self _))
  have e : endpoint W b = 1/|b| := ite_eq_right hb
  rw [div_eq_mul_inv] at h e
  linarith only [ca,cb,h,e]

end Good
end GaussCircle.Dual.Pair.High
