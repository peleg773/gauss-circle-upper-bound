module

public import GaussCircle.Dual.HighModes
public import GaussCircle.Dual.Poisson.IntegralTests
import Mathlib.Analysis.Real.Pi.Bounds

/-! Derivative tests for a single Poisson mode. In particular, no
asymptotic expansion is needed for a mode near an endpoint slope. -/
set_option maxHeartbeats 1400000
@[expose] public noncomputable section
namespace GaussCircle.Dual.Pair.High
open Real MonomialSpacing VanDerCorput

def scaleW (H : ℕ) (r : ℝ) (i : ℕ) := H/√(H*r*(2:ℝ)^i)
def scaleK (H : ℕ) (r : ℝ) (i : ℕ) := (2:ℝ)^i*r/(10^4*H)

variable {T ρ U r m : ℝ} {H q i v : ℕ} {p : Row}

private def F (T : ℝ) (p : Row) (v : ℕ) (n : ℤ) (x : ℝ) :=
  2*π*(rowPhase T p v x - n*x)
private def F' (T : ℝ) (p : Row) (v : ℕ) (n : ℤ) (x : ℝ) :=
  2*π*(rowSlope T p v x - n)
private def F'' (T : ℝ) (p : Row) (v : ℕ) (x : ℝ) := 2*π*bend T p v x

private theorem mode_eq (T : ℝ) (H : ℕ) (p : Row) (v : ℕ) (n : ℤ) :
    mode T H p v n = ∫ x in (H:ℝ)..2*H, Complex.exp (↑(F T p v n x) * Complex.I) := by
  apply intervalIntegral.integral_congr
  intro x _
  dsimp only [F]
  rw [e_as_exp,mul_comm Complex.I]

private theorem jets (T : ℝ) (p : Row) (v : ℕ) (n : ℤ) {x : ℝ} (xp : 0 < x) :
    HasDerivAt (F T p v n) (F' T p v n x) x ∧
    HasDerivAt (F' T p v n) (F'' T p v x) x ∧ ContinuousAt (F'' T p v) x := by
  have h : HasDerivAt (fun z : ℝ => (n:ℝ)*z) (n:ℝ) x := by
    simpa only [mul_one] using (hasDerivAt_id' x).const_mul (n:ℝ)
  exact ⟨((phase_jet T p v xp).sub h).const_mul _,
    ((slope_jet T p v xp).sub_const _).const_mul _,
    continuousAt_const.mul (bend_cont T p v xp)⟩

namespace Good
variable (g : Good T ρ U r H q i) (hp : p ∈ rectangle (Z ρ U r) (U*r))
  (hv : v ∈ frequencies q i)
include g
theorem one_le_scaleW : 1 ≤ scaleW H r i := by
  have rp := g.rp
  have h := g.hp
  rw [scaleW,one_le_div (by positivity)]
  apply Real.sqrt_le_iff.mpr
  rw [mul_assoc,sq]
  exact ⟨h.le,mul_le_mul_of_nonneg_left
    ((mul_le_of_le_one_left (by positivity) g.r1).trans g.vh) h.le⟩

theorem scaleK_pos : 0 < scaleK H r i := by
  have := g.hp
  have := g.rp
  unfold scaleK
  positivity

theorem scale_eq : (√(scaleK H r i))⁻¹ = 100*scaleW H r i := by
  have := g.hp
  have := g.rp
  apply (sq_eq_sq₀ (by positivity) (by unfold scaleW; positivity)).mp
  unfold scaleW
  rw [inv_pow,Real.sq_sqrt g.scaleK_pos.le,mul_pow,div_pow,Real.sq_sqrt (by positivity)]
  unfold scaleK
  field_simp
  ring

include hp
theorem mode_first (n : ℤ) (mp : 0 < m)
    (away : ∀ x ∈ Set.Icc (H:ℝ) (2*H), m ≤ |rowSlope T p v x - n|) :
    ‖mode T H p v n‖ ≤ 4/m := by
  have d (x : ℝ) (hx : x ∈ Set.Icc (H:ℝ) (2*H)) := jets T p v n (g.hp.trans_le hx.1)
  rw [mode_eq]
  apply Poisson.vanDerCorput_integral_first_deriv (F':=F' T p v n) (F'':=F'' T p v)
    (by linarith only [g.hp]) mp (fun x h => (d x h).1) (fun x h => (d x h).2.1)
    (fun x h => (d x h).2.2.continuousWithinAt)
    (Or.inr fun x h => mul_nonpos_of_nonneg_of_nonpos (by positivity) (g.bend_nonpos hp h.1))
  intro x hx
  rw [F',abs_mul,abs_of_pos (by positivity : 0 < 2*π)]
  exact (away x hx).trans (le_mul_of_one_le_left (abs_nonneg _) (by linarith [Real.pi_gt_three]))

include hv
theorem scale_le {x : ℝ} (hx : x ∈ Set.Icc (H:ℝ) (2*H)) :
    scaleK H r i ≤ (v:ℝ)*curvature T p.2 p.1 x := by
  have vl : (2:ℝ)^i ≤ v := by exact_mod_cast (range_frequency hv).1
  have := g.rp
  rw [scaleK,mul_div_assoc]
  exact mul_le_mul vl ((g.window hp).curvature_bounds hx.1 hx.2).1 (by positivity) (by positivity)

theorem mode_second (n : ℤ) : ‖mode T H p v n‖ ≤ 800*scaleW H r i := by
  have d (x : ℝ) (hx : x ∈ Set.Icc (H:ℝ) (2*H)) := jets T p v n (g.hp.trans_le hx.1)
  rw [mode_eq]
  apply le_trans (b:=8/√(scaleK H r i)) _ (by rw [div_eq_mul_inv,g.scale_eq]; exact le_of_eq (by ring))
  apply Poisson.vanDerCorput_integral_second_deriv (F':=F' T p v n) (F'':=F'' T p v)
    (by linarith only [g.hp]) g.scaleK_pos (fun x h => (d x h).1) (fun x h => (d x h).2.1)
    (fun x h => (d x h).2.2.continuousWithinAt)
  intro x hx
  have h := g.scale_le hp hv hx
  rw [F'',abs_mul,abs_of_pos (by positivity : 0 < 2*π),bend,mul_neg,abs_neg]
  exact (h.trans (le_abs_self _)).trans
    (le_mul_of_one_le_left (abs_nonneg _) (by linarith [Real.pi_gt_three]))

end Good
end GaussCircle.Dual.Pair.High
