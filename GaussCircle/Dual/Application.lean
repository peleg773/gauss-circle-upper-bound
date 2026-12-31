module

public import GaussCircle.Dual.Exponents

/-! Apply (36) and the arithmetic pair estimate to the §7.2 dual
sum, including the factor M/(H√ρ) and the cost of averaging the endpoints. -/
set_option maxHeartbeats 1200000
@[expose] public noncomputable section
namespace GaussCircle.Dual
open Finset Real

def variationConstant : ℝ := 1+2*π*(100^7*2^7)

def rowConstant (A C η : ℝ) :=
  2*(1*2) + variationConstant * (C * ((2:ℝ)^η * (3 * bracketConstant A)))

theorem rowConstant_pos {A C : ℝ} (ha : 0 < A) (hc : 0 < C) (η : ℝ) :
    0 < rowConstant A C η := by
  unfold rowConstant variationConstant bracketConstant fifthConstant deltaConstant ratioConstant
  positivity

theorem price {T p m η L A B C : ℝ} {H : ℕ} (ht : 1 ≤ T)
    (hl : 0.639 ≤ p) (hu : p ≤ 9/14) (hml : 0.4946 ≤ m) (hm : m ≤ 1/2) (he : 0 ≤ η)
    (hh : (H:ℝ) = T^(h p m)) (hal : T^(2*p-1)/2 ≤ L) (hlu : L ≤ 3*T^(2*p-1))
    (ha : 0 < A) (hc : 0 < C) (hb : 0 ≤ B) (hpairs : B ≤ A*T^(2*p-1+η)) :
    let J := sixthLength T p m
    T^(m-h p m-p/2) *
      (2*(H:ℝ)*J + variationConstant * cost J (D T p m) (D' T p m) η C B L/J) ≤
      rowConstant A C η * T^(sievePower p m + 2*η) := by
  intro J
  have ht' : 0 < T := by linarith
  have hj := sixth_bounds ht (by linarith : 0.6255 ≤ p) hm
  have hj' : 0 < (J:ℝ) := by exact_mod_cast (show 0 < J from hj.1)
  have hu' : Size T (J:ℝ) 2 (ξ p-m) := ⟨hj'.le,by norm_num,hj.2.2⟩
  have hv := (hu'.weaken ht (show ξ p-m ≤ 1 by unfold ξ; linarith)).pow ht' he
  have hH : Size T (H:ℝ) 1 (h p m) :=
    ⟨Nat.cast_nonneg _,by norm_num,by rw [one_mul,hh]⟩
  have hL : Size T L 3 (2*p-1) := ⟨le_trans (by positivity) hal,by norm_num,hlu⟩
  have ha₁ := ((hH.mul hu' ht').apply_constant (by norm_num : (0:ℝ) < 2))
  have ha₂ := bracket ht hl hu hm he hal ha hb hpairs
  have hvc : 0 < variationConstant := by unfold variationConstant; positivity
  have ha₃ := ((hv.mul (hL.mul ha₂ ht') ht').apply_constant hc).apply_constant hvc
  have eq : variationConstant * cost J (D T p m) (D' T p m) η C B L/J =
      variationConstant * (C*((J:ℝ)^η*(L*Sieve.discreteTerms J (D T p m) (delta T p m) B L))) := by
    have cancel (z : ℝ) : variationConstant * (C*(J:ℝ)^η*J*L*z)/J =
        variationConstant * (C*((J:ℝ)^η*(L*z))) := by field_simp
    exact cancel _
  rw [eq, mul_assoc 2 (H:ℝ)]
  have hcost : ξ p-p/2 ≤ sievePower p m :=
    (le_max_right _ _).trans (le_max_right _ _)
  let e := sievePower p m + 2*η - (m-h p m-p/2)
  have he₁ : h p m + (ξ p-m) ≤ e := by unfold e; linarith
  have he₂ : 1*η + (2*p-1 + (sievePower p m-p/2+η)) ≤ e := by unfold e h; linarith
  have hsum := (ha₁.weaken ht he₁).add (ha₃.weaken ht he₂)
  exact ((hsum.scale ht' (m-h p m-p/2)).weaken ht (by unfold e; linarith)).le

end GaussCircle.Dual
