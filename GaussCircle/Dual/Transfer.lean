module

public import GaussCircle.Dual.Wang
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
      4*D T b.p b.m ≤ 1 → let J := sixthLength T b.p b.m
      OuterEstimate J (D T b.p b.m) (delta T b.p b.m) (K*(J:ℝ)^η)

/-- Three-coordinate ordered-pair bound B ≼ HU on p. 25. -/
def ArithmeticPairs : Prop :=
  ∀ η : ℝ, 0 < η → ∃ A : ℝ, 0 < A ∧
    ∀ T : ℝ, 4 ≤ T → ∀ (b : Block T) (H : ℕ), b.H = H → middleRange b.p b.m →
      ∀ ω : ℝ, |ω| ≤ 1/4 →
        (pairs (sixthLength T b.p b.m) T ω (sites H (band (T^(b.p-b.m)))) : ℝ) ≤
          A*T^(2*b.p-1+η)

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

theorem middle_of_sources (levels : LocalizedLevels) (count : ArithmeticPairs) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 4 ≤ T →
      ∀ (b : Block T) (H : ℕ), b.H = H → middleRange b.p b.m →
        b.S ≤ C*T^(θ+ε) := by
  intro ε hε
  let η := ε/2
  have he : 0 < η := by unfold η; positivity
  obtain ⟨K,hk,hk',hl⟩ := levels (η/57) (by positivity)
  obtain ⟨A,ha,hcount⟩ := count η he
  have hloss : 1 ≤ levelLoss K := by
    unfold levelLoss
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hk)) (by norm_num)
  obtain ⟨C,hc,hd⟩ := middle hloss ha he.le
  let F := 800000 * (4*fifthConstant)^20
  have fp : 0 < F := by unfold F fifthConstant; positivity
  refine ⟨max F (52428800000+1568*C),lt_of_lt_of_le fp (le_max_left _ _),?_⟩
  intro T hT b H hh hr
  have ht : 1 ≤ T := by linarith
  have hm := (b.parameters hT).1
  by_cases hw : 4*D T b.p b.m ≤ 1
  case neg =>
    exact (Wang.wide b hT (by linarith only [hr.1]) (by linarith)).trans
      (mul_le_mul (le_max_left _ _) (Real.rpow_le_rpow_of_exponent_le ht (by linarith))
        (by positivity) (fp.le.trans (le_max_left _ _)))
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  apply block_of_rows b hT hh (by unfold θ; linarith [hr.2.1,hr.2.2]) hε.le
  intro ω hω l u a ha' hi
  have hlev := level_input ht hr hm he hk hk' (hl T hT b hr hw)
  have hr' := hd b ω hT hh hr.1 hr.2.1 hr.2.2 hlev
    (hcount T hT b H hh hr ω hω) l u a ha' hi
  have hθ := sieve_le hr.2.1 hm
  exact hr'.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le ht (by unfold η; linarith)) hc.le)

end GaussCircle.Dual
