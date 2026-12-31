/-
Adapted from Marcin Bartosiak's gauss-circle-23-74 (Apache-2.0).
Modified imports, namespaces and statements. See PairProvenance.md.
-/
module

public import GaussCircle.Dual.PairInversion
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Pow

/-! The derivatives in [C, (4.13)] with positive curvature magnitude. -/
@[expose] public noncomputable section
namespace GaussCircle.Dual.Pair
open Real

def harmonicSlope (T k n h : ℝ) := (1+shiftRoot T k n/h^(1/9:ℝ))^8-1

def curvature (T k n h : ℝ) :=
  8*(shiftRoot T k n/h^(1/9:ℝ))/(9*h)*(1+shiftRoot T k n/h^(1/9:ℝ))^7

theorem ninth_jet {h : ℝ} (hp : 0 < h) :
    HasDerivAt (fun x : ℝ ↦ x^(1/9:ℝ)) (h^(1/9:ℝ)/(9*h)) h := by
  have d := Real.hasDerivAt_rpow_const (p:=1/9) (Or.inl hp.ne')
  convert d using 1
  rw [Real.rpow_sub_one hp.ne']; ring

/-- The first two signed derivatives in (4.13), evaluated at any
    positive real harmonic, with the original phase amplitude. -/
theorem predicted_jets (T k n : ℝ) {h : ℝ} (hp : 0 < h) :
    HasDerivAt (predictedShift T k n) (harmonicSlope T k n h) h ∧
    HasDerivAt (harmonicSlope T k n)
      (-curvature T k n h) h := by
  let a := shiftRoot T k n
  let H := h^(1/9:ℝ)
  have Hr := ninth_jet hp
  have Hp : 0 < H := Real.rpow_pos_of_pos hp _
  have eq : H^9=h := by dsimp [H]; rw [← Real.rpow_mul_natCast hp.le]; norm_num
  constructor
  · have d := (((Hr.add_const a).pow 9).sub (hasDerivAt_id h))
    convert d using 1 <;> try rfl
    change (1+a/H)^8-1 = 9*(H+a)^8*(H/(9*h))-1
    rw [← eq,show 1+a/H=(H+a)/H by field_simp]
    field_simp
  · have d := (((((hasDerivAt_const h a).div Hr Hp.ne').const_add 1).pow 8).sub_const 1)
    convert d using 1 <;> try rfl
    change -(8*(a/H)/(9*h)*(1+a/H)^7) = 8*(1+a/H)^7*((0*H-a*(H/(9*h)))/H^2)
    field_simp; ring

end GaussCircle.Dual.Pair
