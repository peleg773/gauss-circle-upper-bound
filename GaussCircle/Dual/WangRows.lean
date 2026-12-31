module

public import GaussCircle.Dual.Wang

/-! The two powers in the first sieve calculation on page 26. -/
set_option maxHeartbeats 1000000
@[expose] public noncomputable section
namespace GaussCircle.Dual

/-- The same count is used in the two overlapping sieve ranges. -/
def FifthPairs : Prop :=
  ∀ η : ℝ, 0 < η → ∃ A : ℝ, 0 < A ∧
    ∀ T : ℝ, 4 ≤ T → ∀ (b : Block T) (H : ℕ), b.H = H →
      0.6255 ≤ b.p → b.p ≤ 9/14 → 1/12 ≤ h b.p b.m → ∀ ω : ℝ,
        (pairs (sixthLength T b.p b.m) T ω (sites H (band (T^(b.p-b.m)))) : ℝ) ≤
          A*T^(2*b.p-1+η)

namespace Wang
open Finset Real

def factor (A : ℝ) :=
  (deltaConstant*fifthConstant*ratioConstant A)^(1/30:ℝ) +
  (deltaConstant*ratioConstant A)^(1/20:ℝ)

theorem two_terms {T p m η L A B : ℝ} (ht : 1 ≤ T) (hl : 0.6255 ≤ p)
    (hu : p ≤ 9/14) (hm : m ≤ 1/2) (he : 0 ≤ η)
    (hal : T^(2*p-1)/2 ≤ L) (ha : 0 < A) (hb : 0 ≤ B)
    (hpairs : B ≤ A*T^(2*p-1+η)) :
    Size T (terms (D T p m) (delta T p m) B L) (factor A) (wangPower p m-p/2+η) := by
  have ht' : 0 < T := by linarith
  have h₁ := ratio_size ht' hal ha hb hpairs
  have h₂ : Size T (D T p m) fifthConstant (d₅ p m) :=
    ⟨by unfold D; positivity, by norm_num [fifthConstant], (width_eq ht' p m).le⟩
  have h₃ : Size T (delta T p m) deltaConstant (d₆ p) :=
    ⟨by unfold delta D'; positivity,by norm_num [deltaConstant],delta_bound ht hl hu hm⟩
  have h30 := ((h₃.mul h₂ ht').mul h₁ ht').pow ht' (by norm_num : (0:ℝ) ≤ 1/30)
  have h20 := (h₃.mul h₁ ht').pow ht' (by norm_num : (0:ℝ) ≤ 1/20)
  refine (h30.weaken ht ?_).add (h20.weaken ht ?_)
  · have hi : (1+4*p+5*m+6*ξ p)/30 ≤ wangPower p m :=
      (le_max_left _ _).trans (le_max_left _ _)
    unfold d₅ d₆
    linarith
  · have hi : (1+3*p+6*ξ p)/20 ≤ wangPower p m :=
      (le_max_right _ _).trans (le_max_left _ _)
    unfold d₆
    linarith

def constant (A C η : ℝ) :=
  2*(1*2) + variationConstant * (C * ((2:ℝ)^η * (3 * factor A)))

theorem normalized {T p m η L A B C : ℝ} {H : ℕ} (ht : 1 ≤ T)
    (hl : 0.6255 ≤ p) (hu : p ≤ 9/14) (hm : m ≤ 1/2) (he : 0 ≤ η)
    (hhm : 1/12 ≤ h p m) (hh : (H:ℝ) = T^(h p m)) (hal : T^(2*p-1)/2 ≤ L) (hlu : L ≤ 3*T^(2*p-1))
    (ha : 0 < A) (hc : 0 < C) (hb : 0 ≤ B) (hpairs : B ≤ A*T^(2*p-1+η)) :
    let J := sixthLength T p m
    T^(m-h p m-p/2) *
      (2*(H:ℝ)*J + variationConstant * (C*(J:ℝ)^η*J*L*terms (D T p m) (delta T p m) B L)/J) ≤
      constant A C η * T^(wangPower p m + 2*η) := by
  intro J
  have ht' : 0 < T := by linarith
  have hj := sixth_bounds ht hl hm
  have hj' : 0 < (J:ℝ) := by exact_mod_cast (show 0 < J from hj.1)
  have hu' : Size T (J:ℝ) 2 (ξ p-m) := ⟨hj'.le,by norm_num,hj.2.2⟩
  have hH : Size T (H:ℝ) 1 (h p m) :=
    ⟨Nat.cast_nonneg _,by norm_num,by rw [one_mul,hh]⟩
  have hL : Size T L 3 (2*p-1) := ⟨le_trans (by positivity) hal,by norm_num,hlu⟩
  have h₁ := (hH.mul hu' ht').apply_constant (by norm_num : (0:ℝ) < 2)
  have h₂ := two_terms ht hl hu hm he hal ha hb hpairs
  have hvc : 0 < variationConstant := by unfold variationConstant; positivity
  have hv := (hu'.weaken ht (show ξ p-m ≤ 1 by unfold ξ; unfold h at hhm; linarith)).pow ht' he
  have h₃ := ((hv.mul (hL.mul h₂ ht') ht').apply_constant hc).apply_constant hvc
  have cancel (z : ℝ) : variationConstant * (C*(J:ℝ)^η*J*L*z)/J =
      variationConstant * (C*((J:ℝ)^η*(L*z))) := by field_simp
  rw [cancel, mul_assoc 2 (H:ℝ)]
  have hcost : ξ p-p/2 ≤ wangPower p m := le_max_right _ _
  let e := wangPower p m + 2*η - (m-h p m-p/2)
  have he₁ : h p m + (ξ p-m) ≤ e := by unfold e; linarith
  have he₂ : 1*η + (2*p-1 + (wangPower p m-p/2+η)) ≤ e := by unfold e h; linarith
  have hsum := (h₁.weaken ht he₁).add (h₃.weaken ht he₂)
  exact ((hsum.scale ht' (m-h p m-p/2)).weaken ht (by unfold e; linarith)).le

end Wang
end GaussCircle.Dual
