/-
Adapted from Marcin Bartosiak's gauss-circle-23-74 (Apache-2.0).
Modified imports, namespaces and statements. See PROVENANCE.md.
-/
module

public import GaussCircle.Recovery.CommonPrime.Geometric
public import Mathlib.Tactic.Abel
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow

set_option maxHeartbeats 1000000
@[expose] public noncomputable section
namespace GaussCircle.Dual
open Finset CommonPrime Real

def rootTaylor (x : ℝ) :=
  1+x/2-x^2/8+x^3/16-5*x^4/128+7*x^5/256-21*x^6/1024
def slopeTaylor (x : ℝ) :=
  1-x/2+3*x^2/8-5*x^3/16+35*x^4/128-63*x^5/256

theorem rootTaylor_jet (x : ℝ) : HasDerivAt rootTaylor (slopeTaylor x/2) x := by
  have d := hasDerivAt_id x
  have jet := (((((((d.div_const 2).const_add 1).sub ((d.pow 2).div_const 8)).add
    ((d.pow 3).div_const 16)).sub (((d.pow 4).const_mul 5).div_const 128)).add
    (((d.pow 5).const_mul 7).div_const 256)).sub (((d.pow 6).const_mul 21).div_const 1024))
  convert jet using 1 <;> try rfl
  dsimp only [slopeTaylor,id_eq]
  ring

/-- Uniform derivative remainder for the order-six sqrt expansion.
    Substitution u=sqrt(1+x)-1 makes both bounds polynomial on u≥0. -/
theorem inverse_sqrt_remainder {x : ℝ} (xp : 0 ≤ x) :
    0 ≤ 1/√(1+x)-slopeTaylor x ∧ 1/√(1+x)-slopeTaylor x ≤ x^6 := by
  let u := √(1+x)-1
  have one : 1 ≤ √(1+x) := by
    simpa using Real.sqrt_le_sqrt (by linarith only [xp] : 1 ≤ 1+x)
  have un : 0 ≤ u := sub_nonneg.mpr one
  have pos : 0 < 1+u := by positivity
  have rt : √(1+x)=1+u := by dsimp [u]; ring
  have eq : x=u*(u+2) := by
    have sq := Real.sq_sqrt (by linarith : 0 ≤ 1+x)
    rw [rt] at sq; nlinarith only [sq]
  rw [rt,eq]
  constructor
  · apply sub_nonneg.mpr
    apply (le_div_iff₀ pos).mpr
    apply sub_nonneg.mp
    dsimp only [slopeTaylor]; ring_nf; positivity
  · apply sub_le_iff_le_add.mpr
    apply (div_le_iff₀ pos).mpr
    apply sub_nonneg.mp
    dsimp only [slopeTaylor]; ring_nf; positivity

theorem osc_chord (x y : ℝ) : ‖osc x-osc y‖ ≤ 2*π*|x-y| := by
  have eq : osc x-osc y=osc y*(osc (x-y)-1) := by
    rw [mul_sub,mul_one,← osc_add]; congr 2; ring
  rw [eq,norm_mul,osc_norm,one_mul]
  have arg : ((x-y:ℝ):ℂ)*(2*π*Complex.I)=Complex.I*((2*π*(x-y):ℝ):ℂ) := by
    push_cast; ring
  simpa only [osc,arg,Real.norm_eq_abs,abs_mul,abs_of_pos (by positivity : 0 < 2*π)]
    using Real.norm_exp_I_mul_ofReal_sub_one_le (x:=2*π*(x-y))

end GaussCircle.Dual
