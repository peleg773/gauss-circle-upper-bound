module

public import GaussCircle.CubicSieveMass

/-! The analytic input to §7.3 is the actual critical moment of a
cubic Weyl sum. We first fix the exponent of the short interval. Then
we use a finite mesh and the trivial bound to make the estimate uniform. -/
set_option maxHeartbeats 800000
@[expose] public noncomputable section
namespace GaussCircle.Cubic
open MeasureTheory Set Smoothing

def sides (J : ℕ) (σ : ℝ) : Point := ![1, 1, (J:ℝ)^(-σ)]

/-- At q = 12 − 2σ, the normalized bound J^(q/2+η) of [GM, Theorem 2]
is J^(q-6+η) after multiplication by the volume J^(-σ). -/
def MomentAt (σ η K : ℝ) : Prop :=
  ∀ J : ℕ, 0 < J → ∀ b : Fin J → ℂ, (∀ k, ‖b k‖ ≤ 1) →
    (∫ y in Icc 0 (sides J σ), ‖weyl J b y‖ ^ (12-2*σ)) ≤
      K*(J:ℝ)^((12-2*σ)-6+η)

/-- Only a fixed-σ cubic moment is assumed. In particular its constant
may depend on σ, and the input mentions no blocks, dual sites or pairs. -/
def Moment : Prop :=
  ∀ σ : ℝ, 0 ≤ σ → σ ≤ 2 → ∀ η : ℝ, 0 < η → ∃ K : ℝ, 1 ≤ K ∧ MomentAt σ η K

namespace Smoothing

variable {J : ℕ} {σ τ η K : ℝ}

theorem mesh (gm : Moment) (he : 0 < η) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ σ : ℝ, 0 ≤ σ → σ ≤ 2 →
      ∃ τ : ℝ, σ ≤ τ ∧ τ ≤ 2 ∧ τ ≤ σ+η ∧ MomentAt τ η K := by
  let t (n : ℕ) := min 2 (n*η)
  have h (n : ℕ) := gm (t n) (by unfold t; positivity) (min_le_left _ _) η he
  choose C hc hC using h
  let s := Finset.range (⌈2/η⌉₊+1)
  let K := ∑ n ∈ s, C n
  have le (n : ℕ) (hn : n ∈ s) : C n ≤ K :=
    Finset.single_le_sum (fun i _ => zero_le_one.trans (hc i)) hn
  refine ⟨K, (hc 0).trans (le 0 (Finset.mem_range.mpr (Nat.succ_pos _))), ?_⟩
  intro σ hσ hσ'
  let n := ⌈σ/η⌉₊
  have hn : n ∈ s := Finset.mem_range.mpr (Nat.lt_succ_of_le
    (Nat.ceil_mono (div_le_div_of_nonneg_right hσ' he.le)))
  have h₁ := (div_le_iff₀ he).mp (Nat.le_ceil (σ/η))
  have h₂ := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (div_nonneg hσ he.le)) he
  rw [add_mul, div_mul_cancel₀ _ he.ne', one_mul] at h₂
  refine ⟨t n, le_min hσ' h₁, min_le_left _ _, (min_le_right _ _).trans h₂.le, ?_⟩
  intro J hj b hb
  exact (hC n J hj b hb).trans (mul_le_mul_of_nonneg_right (le n hn) (by positivity))

private def modulate (z : Point) (b : Fin J → ℂ) (k : Fin J) :=
  b k * wave (k.val+1) z

private theorem weyl_shift (z y : Point) (b : Fin J → ℂ) :
    weyl J b (z+y) = weyl J (modulate z b) y := by
  simp only [weyl, modulate, wave_add, mul_assoc]

private theorem translated (gm : MomentAt τ η K) (hj : 0 < J)
    {b : Fin J → ℂ} (hb : ∀ k, ‖b k‖ ≤ 1) (z : Point) :
    (∫ y in Icc z (z+sides J τ), ‖weyl J b y‖ ^ (12-2*τ)) ≤
      K*(J:ℝ)^((12-2*τ)-6+η) := by
  have hm (k) : ‖modulate z b k‖ ≤ 1 := by
    simpa only [modulate, norm_mul, norm_wave, mul_one] using hb k
  refine le_trans (le_of_eq ?_) (gm J hj _ hm)
  rw [← integral_indicator measurableSet_Icc, ← integral_add_left_eq_self _ z,
    ← integral_indicator measurableSet_Icc]
  apply integral_congr_ae
  filter_upwards with y
  have hy : z+y ∈ Icc z (z+sides J τ) ↔ y ∈ Icc 0 (sides J τ) := by simp
  by_cases h : y ∈ Icc 0 (sides J τ)
  · rw [indicator_of_mem (hy.mpr h), indicator_of_mem h, weyl_shift]
  · rw [indicator_of_notMem (mt hy.mp h), indicator_of_notMem h]

private theorem weyl_norm {b : Fin J → ℂ} (hb : ∀ k, ‖b k‖ ≤ 1) (y : Point) :
    ‖weyl J b y‖ ≤ J := by
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _ : Fin J, (1:ℝ) := Finset.sum_le_sum fun k _ => by
      rw [norm_mul, norm_wave, mul_one]; exact hb k
    _ = _ := by simp

/-- Round the interval exponent upwards, then raise the moment order
back to q using the sup norm. The mesh loss occurs only in the cover. -/
theorem local_moment (gm : MomentAt τ η K) (hj : 0 < J) (ht : τ ≤ 2)
    {q : ℝ} (hq : 12-2*τ ≤ q) {b : Fin J → ℂ} (hb : ∀ k, ‖b k‖ ≤ 1) (z : Point) :
    (∫ y in Icc z (z+sides J τ), ‖weyl J b y‖ ^ q) ≤ K*(J:ℝ)^(q-6+η) := by
  let p := 12-2*τ
  have hp : 0 < p := by unfold p; linarith
  have hpq : 0 ≤ q-p := sub_nonneg.mpr hq
  have hj' : 0 < (J:ℝ) := by positivity
  have hi : IntegrableOn (fun y => ‖weyl J b y‖ ^ p) (Icc z (z+sides J τ)) :=
    (continuous_moment _ hp).continuousOn.integrableOn_compact isCompact_Icc
  have h (y : Point) : ‖weyl J b y‖ ^ q ≤ (J:ℝ)^(q-p) * ‖weyl J b y‖ ^ p := by
    rcases (norm_nonneg (weyl J b y)).eq_or_lt with h | h
    · rw [← h, Real.zero_rpow (show q ≠ 0 by linarith)]
      positivity
    conv_lhs => rw [show q = q-p+p by ring, Real.rpow_add h]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow h.le (weyl_norm hb y) hpq) (by positivity)
  refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => by positivity)
    (hi.const_mul ((J:ℝ)^(q-p))) (Filter.Eventually.of_forall h)).trans ?_
  rw [integral_const_mul]
  apply (mul_le_mul_of_nonneg_left (translated gm hj hb z)
    (show 0 ≤ (J:ℝ)^(q-p) by positivity)).trans_eq
  rw [mul_left_comm, ← Real.rpow_add hj']
  unfold p
  ring_nf

end Smoothing
end GaussCircle.Cubic
