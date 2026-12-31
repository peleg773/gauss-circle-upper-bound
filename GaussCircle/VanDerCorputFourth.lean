module

public import GaussCircle.VanDerCorputThird

/-! A fourth derivative test by two shifts of lengths R and R². The
condition R⁴ ≤ M is precisely the range needed for the square-root dual.
A common inner shift length avoids any dyadic decomposition or log loss. -/
@[expose] public noncomputable section
namespace GaussCircle.VanDerCorput
open Finset

def diff (f : ℤ → ℝ) (r i : ℤ) := f i - f (i+r)

/-- Two correlations have positive curvature comparable to rt/R⁷. -/
def Fourth (s : Finset ℤ) (f : ℤ → ℝ) (R : ℝ) : Prop :=
  ∀ (r t : ℤ), 0 < r → 0 < t →
    ∀ i ∈ overlap (overlap s r) t, ∀ j ∈ overlap (overlap s r) t, i ≤ j →
      let d := step (diff (diff f r) t) j - step (diff (diff f r) t) i
      (r*t/R^7)/256 * ((j : ℝ) - i) ≤ d ∧ d ≤ 1048576 * (r*t/R^7) * ((j : ℝ) - i)

variable {a M R : ℝ} {s : Finset ℤ} {f : ℤ → ℝ}

private theorem second_corr (hM : 1 ≤ M) (hR : 1 ≤ R)
    (hs : ∀ i ∈ s, a ≤ (i : ℝ) ∧ (i : ℝ) ≤ a+M)
    (hc : Consecutive s) (hf : Fourth s f R)
    {r : ℤ} (hr : 0 < r) (hrR : (r : ℝ) ≤ R)
    (t : ℤ) (ht : 0 < t) (htR : (t : ℝ) ≤ R^2) :
    ‖corr (overlap s r) (diff f r) t‖ ≤
      (10000000000 * (Real.sqrt R / Real.sqrt r)) *
        (M/R^2 + R^2 * Real.sqrt (R^2) * (Real.sqrt t)⁻¹) := by
  have hp : 0 < R := by linarith
  have hm : 0 < M := by linarith
  have h₁ : 0 < (r : ℝ) := by exact_mod_cast hr
  have h₂ : 0 < (t : ℝ) := by exact_mod_cast ht
  let δ := Real.sqrt r * Real.sqrt t / (16 * R^3 * Real.sqrt R)
  have hd : 0 < δ := by dsimp [δ]; positivity
  have he : δ^2 = (r*t/R^7)/256 := by
    dsimp only [δ]
    rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt h₁.le, Real.sq_sqrt h₂.le, Real.sq_sqrt hp.le]
    field_simp
    ring
  let u := overlap (overlap s r) t
  have hu : u ⊆ s := fun i hi => (mem_filter.mp (mem_filter.mp hi).1).1
  have span (i) (hi : i ∈ u) (j) (hj : j ∈ u) (_ : i ≤ j) : (j : ℝ) - i ≤ M := by
    linarith [(hs i (hu hi)).1, (hs j (hu hj)).2]
  refine (second_derivative u ((hc.overlap r).overlap t) (diff (diff f r) t) hd
    (by norm_num : (1:ℝ) ≤ 268435456) hM span ?_).trans ?_
  · intro i hi j hj hij
    obtain ⟨lo,up⟩ := hf r t hr ht i hi j hj hij
    rw [he]
    exact ⟨lo, by linarith only [up]⟩
  let L := Real.sqrt R / Real.sqrt r
  have hl : 1 ≤ L := (one_le_div (by positivity : 0 < Real.sqrt r)).mpr (Real.sqrt_le_sqrt hrR)
  have hl' : 0 < L := by linarith
  have hδ : δ ≤ 1/R^2 := by
    unfold δ
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    have h' := Real.sqrt_le_sqrt htR
    rw [Real.sqrt_sq hp.le] at h'
    calc
      _ ≤ Real.sqrt R * R * R^2 := by gcongr
      _ ≤ _ := by nlinarith only [show 0 ≤ R^3 * Real.sqrt R by positivity]
  have hinv : δ⁻¹ = 16 * L * R^3 * (Real.sqrt t)⁻¹ := by
    dsimp only [δ,L]
    field_simp
  have hmain : M * δ ≤ L * (M/R^2) := by
    calc
      _ ≤ M * (1/R^2) := mul_le_mul_of_nonneg_left hδ hm.le
      _ = 1 * (M/R^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hl (by positivity)
  rw [hinv, Real.sqrt_sq hp.le]
  change _ ≤ 10000000000 * L * _
  have hn : 0 ≤ L * (M/R^2) := by positivity
  have ht' : 0 ≤ L * R^3 * (Real.sqrt t)⁻¹ := by positivity
  linarith only [hn, ht', hmain]

private theorem first_corr (hM : 1 ≤ M) (hR : 1 ≤ R) (hRM : R^4 ≤ M)
    (hs : ∀ i ∈ s, a ≤ (i : ℝ) ∧ (i : ℝ) ≤ a+M)
    (hc : Consecutive s) (hf : Fourth s f R)
    {r : ℤ} (hr : 0 < r) (hrR : (r : ℝ) ≤ R) :
    ‖corr s f r‖ ≤ (1000000 * M/R * Real.sqrt R) * (Real.sqrt r)⁻¹ := by
  have hm : 0 < M := by linarith
  have hp : 0 < R := by linarith
  have h₁ : 0 < (r : ℝ) := by exact_mod_cast hr
  let L := Real.sqrt R / Real.sqrt r
  have hl : 1 ≤ L := (one_le_div (by positivity : 0 < Real.sqrt r)).mpr (Real.sqrt_le_sqrt hrR)
  have hl' : 0 < L := by linarith
  have hq : 1 ≤ R^2 := by nlinarith
  have hqm : R^2 ≤ M := by nlinarith [sq_nonneg (R^2-1)]
  have h := third_derivative_on (overlap s r) (diff f r) hM hq hqm
    (by positivity : 0 ≤ 10000000000 * L) (a := a) (fun i hi => hs i (mem_filter.mp hi).1)
    (second_corr hM hR hs hc hf hr hrR)
  change R^2 * ‖corr s f r‖^2 ≤ _ at h
  rw [← pow_mul, show (2:ℕ)*2 = 4 by decide] at h
  apply le_of_sq_le_sq _ (by positivity)
  apply (mul_le_mul_iff_of_pos_left (sq_pos_of_pos hp)).mp
  refine h.trans ?_
  have he : R^2 * (1000000 * M / R * Real.sqrt R * (Real.sqrt r)⁻¹)^2 =
      1000000000000 * M^2 * L^2 := by
    unfold L
    field_simp
    ring
  rw [he]
  have h₁' : 0 ≤ M^2 := sq_nonneg M
  have h₂' := mul_le_mul_of_nonneg_left hRM (show 0 ≤ M * L by positivity)
  have h₃ := mul_le_mul_of_nonneg_left hl h₁'
  have h₄ := mul_le_mul_of_nonneg_left (show L ≤ L^2 by nlinarith) h₁'
  linarith only [h₁', h₂', h₃, h₄]

/-- Fourth derivative estimate in the range R⁴ ≤ M, with R⁻⁷ the scale
of the fourth derivative and M an upper bound for the interval length. -/
theorem fourth_derivative (hM : 1 ≤ M) (hR : 1 ≤ R) (hRM : R^4 ≤ M)
    (hs : ∀ i ∈ s, a ≤ (i : ℝ) ∧ (i : ℝ) ≤ a+M)
    (hc : Consecutive s) (hf : Fourth s f R) :
    R * ‖∑ i ∈ s, e (f i)‖ ^ 2 ≤ 13000000 * M^2 := by
  have hm : 0 < M := by linarith
  have hp : 0 < R := by linarith
  have hq : R ≤ M := le_trans (le_self_pow₀ hR (by decide : (4:ℕ) ≠ 0)) hRM
  have hcard : (s.card : ℝ) ≤ 2*M := by
    refine (card_le_of_span hm.le ?_).trans (by linarith)
    intro i hi j hj _
    linarith [(hs i hi).1, (hs j hj).2]
  refine (shift_bound s f hM hR hq hs (B := 2000002 * M) ?_).trans
    (by nlinarith only [sq_nonneg M])
  have hk : 0 ≤ ⌊R⌋ := Int.floor_nonneg.mpr hp.le
  let t := Icc (0 : ℤ) ⌊R⌋
  let b := fun r : ℤ => if (0:ℤ) = r then 2*M else 0
  let A := 1000000 * M / R * Real.sqrt R
  have ha : 0 ≤ A := by unfold A; positivity
  have hr (r) (hr : r ∈ t) : ‖corr s f r‖ ≤ b r + A * (Real.sqrt r)⁻¹ := by
    rcases (mem_Icc.mp hr).1.eq_or_lt with rfl | hr'
    · simpa [corr_zero, b] using hcard
    · rw [show b r = 0 by simp [b, hr'.ne], zero_add]
      exact first_corr hM hR hRM hs hc hf hr' (Int.le_floor.mp (mem_Icc.mp hr).2)
  refine (sum_le_sum hr).trans ?_
  have h₀ : (∑ r ∈ t, b r) = 2*M :=
    sum_ite_eq_of_mem t 0 (fun _ => 2*M) (mem_Icc.mpr ⟨le_rfl, hk⟩)
  rw [sum_add_distrib, h₀, ← mul_sum]
  have hu := (sum_inv_sqrt _ hk).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Int.floor_le R)) (by norm_num : (0:ℝ) ≤ 2))
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left hu ha)).trans_eq ?_
  unfold A
  rw [show 1000000 * M/R * Real.sqrt R * (2 * Real.sqrt R) =
    2000000 * M/R * (Real.sqrt R)^2 by ring, Real.sq_sqrt hp.le, div_mul_cancel₀ _ hp.ne']
  ring

end GaussCircle.VanDerCorput
