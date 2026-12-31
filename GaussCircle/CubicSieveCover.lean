module

public import GaussCircle.CubicSieveMoment

/-! Covering the third coordinate by short intervals is a step in
estimating the integral only. Pair distances there remain Euclidean. -/
set_option maxHeartbeats 900000
@[expose] public noncomputable section
namespace GaussCircle.Cubic.Smoothing
open MeasureTheory Set

def window (D : ℝ) : Set Point := Icc ![-1,-1,-D] ![1,1,D]

theorem mem_window {D : ℝ} {y : Point} :
    y ∈ window D ↔ |y 0| ≤ 1 ∧ |y 1| ≤ 1 ∧ |y 2| ≤ D := by
  constructor
  · intro h
    exact ⟨abs_le.mpr ⟨h.1 0,h.2 0⟩, abs_le.mpr ⟨h.1 1,h.2 1⟩, abs_le.mpr ⟨h.1 2,h.2 2⟩⟩
  · rintro ⟨h₀,h₁,h₂⟩
    constructor <;> intro i <;> rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl
    · exact (abs_le.mp h₀).1
    · exact (abs_le.mp h₁).1
    · exact (abs_le.mp h₂).1
    · exact (abs_le.mp h₀).2
    · exact (abs_le.mp h₁).2
    · exact (abs_le.mp h₂).2

private theorem cover_integral {ι : Type*} (s : Finset ι) (A : ι → Set Point)
    {W : Set Point} (hw : MeasurableSet W) (hA : ∀ i, IsCompact (A i))
    (hc : ∀ y ∈ W, ∃ i ∈ s, y ∈ A i)
    {f : Point → ℝ} (hf : Continuous f) (hn : ∀ y, 0 ≤ f y)
    {B : ℝ} (hb : ∀ i, (∫ y in A i, f y) ≤ B) :
    (∫ y in W, f y) ≤ (s.card:ℝ)*B := by
  have hi (i : ι) : Integrable ((A i).indicator f) volume :=
    (integrable_indicator_iff (hA i).measurableSet).mpr
      (hf.continuousOn.integrableOn_compact (hA i))
  have hpos (i : ι) (y : Point) : 0 ≤ (A i).indicator f y :=
    indicator_nonneg (fun y _ => hn y) _
  have h (y : Point) : W.indicator f y ≤ ∑ i ∈ s, (A i).indicator f y := by
    by_cases hy : y ∈ W
    · obtain ⟨i,hi',hy'⟩ := hc y hy
      rw [indicator_of_mem hy, ← indicator_of_mem hy' f]
      exact Finset.single_le_sum (fun i _ => hpos i y) hi'
    · rw [indicator_of_notMem hy]
      exact Finset.sum_nonneg (fun i _ => hpos i y)
  rw [← integral_indicator hw]
  refine (integral_mono_of_nonneg (Filter.Eventually.of_forall
    (indicator_nonneg (fun y _ => hn y))) (integrable_finsetSum _ (fun i _ => hi i))
    (Filter.Eventually.of_forall h)).trans ?_
  rw [integral_finsetSum _ (fun i _ => hi i)]
  calc
    _ ≤ ∑ _i ∈ s, B := Finset.sum_le_sum fun i _ => by
      rw [integral_indicator (hA i).measurableSet]; exact hb i
    _ = _ := by simp

private def base (b : Bool) : ℝ := if b then 0 else -1

private theorem base_mem {x : ℝ} (h : |x| ≤ 1) :
    base (decide (0 ≤ x)) ≤ x ∧ x ≤ base (decide (0 ≤ x)) + 1 := by
  rw [abs_le] at h
  simp only [base, decide_eq_true_eq]
  split <;> constructor <;> linarith

private def corner (J : ℕ) (D τ : ℝ) (i : (Bool × Bool) × ℕ) : Point :=
  ![base i.1.1, base i.1.2, (i.2:ℝ)/(J:ℝ)^τ - D]

private def tiles (J : ℕ) (D τ : ℝ) : Finset ((Bool × Bool) × ℕ) :=
  Finset.univ ×ˢ Finset.range (⌊2*D*(J:ℝ)^τ⌋₊+1)

variable {J : ℕ} {D τ η K : ℝ}

private theorem cover (hj : 0 < J) (y : Point) (hy : y ∈ window D) :
    ∃ i ∈ tiles J D τ, y ∈ Icc (corner J D τ i) (corner J D τ i + sides J τ) := by
  obtain ⟨h₀,h₁,h₂⟩ := mem_window.mp hy
  have h₀' := base_mem h₀
  have h₁' := base_mem h₁
  let w := (J:ℝ)^τ
  have hw : 0 < w := by unfold w; positivity
  let n := ⌊(y 2 + D)*w⌋₊
  rw [abs_le] at h₂
  have hn : n ≤ ⌊2*D*w⌋₊ :=
    Nat.floor_mono (mul_le_mul_of_nonneg_right (by linarith) hw.le)
  have hl : (n:ℝ)/w - D ≤ y 2 := by
    rw [sub_le_iff_le_add, div_le_iff₀ hw]
    exact Nat.floor_le (mul_nonneg (by linarith) hw.le)
  have hu : y 2 ≤ (n:ℝ)/w - D + (J:ℝ)^(-τ) := by
    rw [Real.rpow_neg (by positivity)]
    have h : y 2 + D < ((n:ℝ)+1)/w := (lt_div_iff₀ hw).mpr (Nat.lt_floor_add_one _)
    rw [add_div, one_div] at h
    change y 2 ≤ (n:ℝ)/w - D + w⁻¹
    linarith
  refine ⟨((decide (0 ≤ y 0),decide (0 ≤ y 1)),n),
    Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr (Nat.lt_succ_of_le hn)⟩, ?_⟩
  constructor <;> intro i <;> rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl
  · exact h₀'.1
  · exact h₁'.1
  · exact hl
  · exact h₀'.2
  · exact h₁'.2
  · exact hu

theorem window_of_tiles {q B : ℝ} {b : Fin J → ℂ} (hj : 0 < J)
    (hd : 0 < D) (hq : 0 < q) (hB : 0 ≤ B)
    (localBound : ∀ z : Point, (∫ y in Icc z (z+sides J τ), ‖weyl J b y‖ ^ q) ≤ B) :
    (∫ y in window D, ‖weyl J b y‖ ^ q) ≤ 4*(2*D*(J:ℝ)^τ+1) * B := by
  let A := fun i => Icc (corner J D τ i) (corner J D τ i + sides J τ)
  have hc : ((tiles J D τ).card:ℝ) ≤ 4*(2*D*(J:ℝ)^τ+1) := by
    norm_num [tiles]
    linarith [Nat.floor_le (by positivity : 0 ≤ 2*D*(J:ℝ)^τ)]
  exact (cover_integral (tiles J D τ) A measurableSet_Icc (fun _ => isCompact_Icc)
    (cover hj) (continuous_moment b hq)
    (fun _ => by positivity) (fun _ => localBound _)).trans
      (mul_le_mul_of_nonneg_right hc hB)

theorem window_moment (gm : MomentAt τ η K) (hk : 1 ≤ K) (hj : 0 < J)
    (ht : τ ≤ 2) (hd : 0 < D) {q : ℝ} (hq : 12-2*τ ≤ q)
    {b : Fin J → ℂ} (hb : ∀ k, ‖b k‖ ≤ 1) :
    (∫ y in window D, ‖weyl J b y‖ ^ q) ≤
      4*(2*D*(J:ℝ)^τ+1) * (K*(J:ℝ)^(q-6+η)) := by
  have hK := zero_le_one.trans hk
  exact window_of_tiles hj hd (by linarith) (by positivity) (local_moment gm hj ht hq hb)

end GaussCircle.Cubic.Smoothing
