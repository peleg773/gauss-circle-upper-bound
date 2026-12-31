module

public import GaussCircle.Dual.Middle
public import GaussCircle.Separation

/-! The two-interval branch on the original reciprocal sums, conditional
on the source estimates. Each source uses the same length and rectangle. -/
set_option maxHeartbeats 1000000
@[expose] public noncomputable section
namespace GaussCircle.Dual
open Finset Sieve.Separation

def middleRange (p m : ℝ) : Prop := 0.639 ≤ p ∧ p ≤ 9/14 ∧ 0.4946 ≤ m

def minConstant := (fifthConstant / deltaConstant^(4/15:ℝ))⁻¹

/-- The outstanding Fourier localization, separation and decoupling
bounds in §6, only at the scales of the application. -/
def LocalizedLevels : Prop :=
  ∀ η : ℝ, 0 < η → ∃ K : ℝ, 1 ≤ K ∧ minConstant ≤ K ∧
    ∀ T : ℝ, 4 ≤ T → ∀ b : Block T, middleRange b.p b.m →
      let J := sixthLength T b.p b.m
      OuterEstimate J (D T b.p b.m) (delta T b.p b.m) (K*(J:ℝ)^η)

/-- Three-coordinate ordered-pair bound B ≼ HU on p. 25. -/
def ArithmeticPairs : Prop :=
  ∀ η : ℝ, 0 < η → ∃ A : ℝ, 0 < A ∧
    ∀ T : ℝ, 4 ≤ T → ∀ (b : Block T) (H : ℕ), b.H = H → middleRange b.p b.m →
      ∀ ω : ℝ, |ω| ≤ 1/4 →
        (pairs (sixthLength T b.p b.m) T ω (sites H (band (T^(b.p-b.m)))) : ℝ) ≤
          A*T^(2*b.p-1+η)

/-- The van der Corput transformation and amplitude removal at the
start of §7.2, for integer H. The prefix and the additive phase are
absorbed in the coefficients. -/
def MiddleTransform : Prop :=
  ∀ η : ℝ, 0 < η → ∃ A : ℝ, 0 < A ∧
    ∀ T : ℝ, 4 ≤ T → ∀ (b : Block T) (H : ℕ), b.H = H → middleRange b.p b.m →
      ∃ (ω : ℝ) (l u : ℕ → ℕ) (a : ℕ → ℂ), |ω| ≤ 1/4 ∧
        (∀ i, ‖a i‖ ≤ 1) ∧
        (∀ i ∈ Ico H (2*H), Ico (l i) (u i) ⊆ band (T^(b.p-b.m))) ∧
        b.S ≤ A*T^η * (T^(b.m-h b.p b.m-b.p/2) * ‖rowSum T ω H l u a‖ + 1 +
          T^(b.m-b.p/2))

theorem level_input {T p m K η : ℝ} (ht : 1 ≤ T) (hr : middleRange p m)
    (hm : m ≤ 1/2) (he : 0 < η) (hk : 1 ≤ K) (hk' : minConstant ≤ K)
    (ho : OuterEstimate (sixthLength T p m) (D T p m) (delta T p m)
      (K*(sixthLength T p m : ℝ)^(η/57))) :
    Sieve.LevelEstimate (sixthLength T p m) (D T p m) (delta T p m)
      (levelLoss K * (sixthLength T p m : ℝ)^η) := by
  obtain ⟨lo,hi,ml⟩ := hr
  have hj := (sixth_bounds ht (by linarith : 0.6255 ≤ p) hm).1
  have hj' : 1 ≤ (sixthLength T p m : ℝ) := by exact_mod_cast hj
  have ht' : 0 < T := by linarith
  have hp : 0 < D T p m := by unfold D; positivity
  have hc : 0 < fifthConstant / deltaConstant^(4/15:ℝ) := by
    unfold fifthConstant deltaConstant
    positivity
  have hd := lower_width ht lo hi ml hm
  rw [mul_assoc, ← le_inv_mul_iff₀ hc] at hd
  have hpow := Real.one_le_rpow hj' (by positivity : 0 ≤ η/57)
  have hmul := le_mul_of_one_le_right (by linarith : 0 ≤ K) hpow
  refine level_of_separation_eps hj ⟨by linarith, hp, by unfold delta D'; positivity,
    hk.trans hmul, ?_⟩ ho
  exact hd.trans (mul_le_mul_of_nonneg_right (hk'.trans hmul) hp.le)

theorem middle_of_sources (levels : LocalizedLevels) (count : ArithmeticPairs)
    (trans : MiddleTransform) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 4 ≤ T →
      ∀ (b : Block T) (H : ℕ), b.H = H → middleRange b.p b.m →
        b.S ≤ C*T^(θ+ε) := by
  intro ε hε
  let η := ε/3
  have he : 0 < η := by unfold η; positivity
  obtain ⟨K,hk,hk',hl⟩ := levels (η/57) (by positivity)
  obtain ⟨A,ha,hcount⟩ := count η he
  obtain ⟨F,hf,htrans⟩ := trans η he
  have hloss : 1 ≤ levelLoss K := by
    unfold levelLoss
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hk)) (by norm_num)
  obtain ⟨C,hc,hd⟩ := middle hloss ha he.le
  refine ⟨F*(C+2), by positivity, ?_⟩
  intro T hT b H hh hr
  have ht : 1 ≤ T := by linarith
  have ht' : 0 < T := by linarith
  have hm := (b.parameters hT).1
  obtain ⟨ω,l,u,a,hω,hw,hi,hb⟩ := htrans T hT b H hh hr
  have hlev := level_input ht hr hm he hk hk' (hl T hT b hr)
  have hr' := hd b ω hT hh hr.1 hr.2.1 hr.2.2 hlev
    (hcount T hT b H hh hr ω hω) l u a hw hi
  have hθ := sieve_le hr.2.1 hm
  have h₁ := hr'.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le ht (add_le_add_left hθ (2*η))) hc.le)
  have h₂ := Real.one_le_rpow ht (show 0 ≤ θ+2*η by unfold θ; positivity)
  have h₃ := Real.rpow_le_rpow_of_exponent_le ht
    (show b.m-b.p/2 ≤ θ+2*η by unfold θ; linarith [hr.1])
  apply hb.trans
  calc
    _ ≤ F*T^η * ((C+2)*T^(θ+2*η)) := mul_le_mul_of_nonneg_left
      (by linarith only [h₁,h₂,h₃]) (by positivity)
    _ = _ := by
      rw [show θ+ε = η+(θ+2*η) by unfold η; ring,Real.rpow_add ht' η]
      ring

end GaussCircle.Dual
