module

public import GaussCircle.Dual.HighSlope
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! The Poisson modes for [C, (4.12)]. We keep the signed modes at the two
ends of the truncated sum. Only the positive modes can contribute a
stationary term. The original sum uses the opposite half-open convention
to the sharp Poisson formula. -/
set_option maxHeartbeats 1400000
@[expose] public noncomputable section
namespace GaussCircle.Dual.Pair.High
open Real Finset CommonPrime MonomialSpacing VanDerCorput

def rowPhase (T : ℝ) (p : Row) (v : ℕ) (x : ℝ) := (v:ℝ)*predictedShift T p.2 p.1 x
def rowSlope (T : ℝ) (p : Row) (v : ℕ) (x : ℝ) := (v:ℝ)*harmonicSlope T p.2 p.1 x
def bend (T : ℝ) (p : Row) (v : ℕ) (x : ℝ) := (v:ℝ)*(-curvature T p.2 p.1 x)

def mode (T : ℝ) (H : ℕ) (p : Row) (v : ℕ) (n : ℤ) :=
  ∫ x in (H:ℝ)..2*H, e (rowPhase T p v x - (n:ℝ)*x)

def response (T : ℝ) (H : ℕ) (p : Row) (v : ℕ) (n : ℤ) :=
  if 0 < n then osc (-1/8) * term T H p (v,n.toNat) else 0

def extent (r : ℝ) (i : ℕ) := 10^7*r*(2:ℝ)^i
def modes (r : ℝ) (i : ℕ) := Icc (-1:ℤ) (⌈extent r i⌉+1)

variable {T ρ U r x : ℝ} {H q i v : ℕ} {p : Row}

theorem phase_jet (T : ℝ) (p : Row) (v : ℕ) (xp : 0 < x) :
    HasDerivAt (rowPhase T p v) (rowSlope T p v x) x :=
  ((predicted_jets T p.2 p.1 xp).1).const_mul _

theorem slope_jet (T : ℝ) (p : Row) (v : ℕ) (xp : 0 < x) :
    HasDerivAt (rowSlope T p v) (bend T p v x) x :=
  ((predicted_jets T p.2 p.1 xp).2).const_mul _

theorem bend_cont (T : ℝ) (p : Row) (v : ℕ) (xp : 0 < x) :
    ContinuousAt (bend T p v) x := by
  unfold bend curvature
  have xp' := Real.rpow_pos_of_pos xp (1/9)
  fun_prop (disch := positivity)

theorem row_convention (T : ℝ) (H : ℕ) (p : Row) (v : ℕ) :
    ‖original T H p v - ∑ h ∈ Ioc (H:ℤ) (2*H), e (rowPhase T p v h)‖ ≤ 2 := by
  let f (h : ℤ) := e (rowPhase T p v h)
  have eq : original T H p v = ∑ h ∈ Ico (H:ℤ) (2*H), f h := by
    refine sum_bij (fun x _ => (x:ℤ)) ?_ (fun _ _ _ _ h => by omega) ?_ ?_
    · intro x hx
      exact mem_Ico.mpr (by exact_mod_cast mem_Ico.mp hx)
    · intro x hx
      rw [mem_Ico] at hx
      exact ⟨x.toNat,mem_Ico.mpr (by omega),by omega⟩
    · intro x _
      unfold f rowPhase
      rw [Int.cast_natCast,osc_eq_e]
  have le : (H:ℤ) ≤ 2*H := by omega
  have aux := (sum_Ico_add_eq_sum_Icc (f:=f) le).trans (sum_Ioc_add_eq_sum_Icc le).symm
  rw [eq]
  change ‖(∑ h ∈ Ico (H:ℤ) (2*H), f h) - ∑ h ∈ Ioc (H:ℤ) (2*H), f h‖ ≤ 2
  rw [add_comm (∑ h ∈ Ioc (H:ℤ) (2*H), f h)] at aux
  rw [sub_eq_sub_iff_add_eq_add.mpr aux]
  exact (norm_sub_le ..).trans (by simp [f]; norm_num)

namespace Good
variable (g : Good T ρ U r H q i) (hp : p ∈ rectangle (Z ρ U r) (U*r))
  (hv : v ∈ frequencies q i)
include g
theorem extent_one : 1 ≤ extent r i := by
  unfold extent
  linarith only [g.low]

include hp
theorem bend_nonpos (hx : (H:ℝ) ≤ x) : bend T p v x ≤ 0 := by
  have xp := g.hp.trans_le hx
  have tp := g.t
  have kp : 0 < (p.2:ℝ) := Int.cast_pos.mpr (mem_rectangle.mp hp).2.1
  unfold bend
  apply mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _)
  apply neg_nonpos.mpr
  unfold curvature shiftRoot shiftAmplitude
  positivity

include hv
theorem responses :
    (∑ n ∈ modes r i, response T H p v n) =
      osc (-1/8) * ∑ t ∈ Icc 1 v, term T H p (v,t) := by
  let s := (modes r i).filter (fun n => 0 < n ∧ n ≤ (v:ℤ))
  let a := (Icc 1 v).filter (fun t : ℕ => (t:ℤ) ≤ ⌈extent r i⌉+1)
  have l : ∑ n ∈ s, response T H p v n = ∑ n ∈ modes r i, response T H p v n := by
    apply sum_subset (filter_subset ..)
    intro n hn h
    have aux : ⌈extent r i⌉+1 ≤ (v:ℤ) := by
      have vl : (2:ℝ)^i ≤ v := by exact_mod_cast (range_frequency hv).1
      have sl : extent r i ≤ (2:ℝ)^i / 8 := by
        unfold extent
        linarith only [mul_le_mul_of_nonneg_right g.small (show 0 ≤ (2:ℝ)^i by positivity)]
      have e : extent r i ≤ ((v:ℤ)-1:ℤ) := by
        push_cast
        linarith only [sl,vl,g.extent_one]
      have := Int.ceil_le.mpr e
      omega
    have hn' : ¬0 < n := fun hpos => h (mem_filter.mpr ⟨hn,hpos,(mem_Icc.mp hn).2.trans aux⟩)
    simp [response,hn']
  have u : ∑ t ∈ a, term T H p (v,t) = ∑ t ∈ Icc 1 v, term T H p (v,t) := by
    apply sum_subset (filter_subset ..)
    intro t ht h
    unfold term
    dsimp only
    refine ite_eq_right (fun e => h (mem_filter.mpr ⟨ht,?_⟩))
    have le : (t:ℝ) ≤ extent r i := g.stationary_bound hp hv (mem_Icc.mp ht).1 e.1 e.2
    have ce : (t:ℤ) ≤ ⌈extent r i⌉ := by exact_mod_cast le.trans (Int.le_ceil _)
    omega
  rw [← l,← u,mul_sum]
  symm
  refine sum_bij (fun t _ => (t:ℤ)) ?_ (fun _ _ _ _ h => by omega) ?_ ?_
  · intro t ht
    simp only [s,a,modes,mem_filter,mem_Icc] at ht ⊢
    omega
  · intro n hn
    refine ⟨n.toNat,?_,?_⟩ <;> simp only [s,a,modes,mem_filter,mem_Icc] at hn ⊢ <;> omega
  · intro t ht
    have := (mem_Icc.mp (mem_filter.mp ht).1).1
    simp [response, show 0 < t by omega]

end Good
end GaussCircle.Dual.Pair.High
