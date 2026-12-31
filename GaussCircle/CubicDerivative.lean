module

public import GaussCircle.VanDerCorputThird
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! Successive discrete differences of a smoothly varying phase on the
full interval of possible lifts.  The mean value theorem is applied once
per difference, including the shift in the A process. -/

@[expose] public noncomputable section
namespace GaussCircle.Cubic

open VanDerCorput Finset Real

def Inside (M : ℝ) (L : Finset ℤ) := ∀ i ∈ L, M/64 ≤ (i:ℝ) ∧ (i:ℝ) ≤ 500*M

def sample (f : ℝ → ℝ) (i : ℤ) := f i

private theorem diff_mvt {f g : ℝ → ℝ} {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y)
    (h : ∀ z : ℝ, 0 < z → HasDerivAt f (g z) z) :
    ∃ z ∈ Set.Icc x y, f y - f x = g z * (y-x) := by
  rcases hxy.eq_or_lt with rfl | hlt
  · exact ⟨x, ⟨le_rfl, le_rfl⟩, by ring⟩
  obtain ⟨z, hz, he⟩ := exists_hasDerivAt_eq_slope f g hlt
    (fun t ht => (h t (hx.trans_le ht.1)).continuousAt.continuousWithinAt)
    (fun t ht => h t (hx.trans ht.1))
  exact ⟨z, ⟨hz.1.le, hz.2.le⟩, ((eq_div_iff (sub_ne_zero.mpr hlt.ne')).mp he).symm⟩

private theorem step_mvt {f g : ℝ → ℝ} (h : ∀ z : ℝ, 0 < z → HasDerivAt f (g z) z)
    {i : ℤ} (hi : 0 < (i:ℝ)) :
    ∃ z ∈ Set.Icc (i:ℝ) (i+1), step (sample f) i = g z := by
  obtain ⟨z, hz, he⟩ := diff_mvt hi (by linarith : (i:ℝ) ≤ i+1) h
  refine ⟨z, hz, ?_⟩
  unfold step sample
  push_cast
  simpa using he

private theorem second_mvt {f g h : ℝ → ℝ}
    (hf : ∀ z : ℝ, 0 < z → HasDerivAt f (g z) z)
    (hg : ∀ z : ℝ, 0 < z → HasDerivAt g (h z) z)
    {i j : ℤ} (hi : 0 < (i:ℝ)) (hij : i ≤ j) :
    ∃ z ∈ Set.Icc (i:ℝ) (j+1), step (sample f) j - step (sample f) i = h z * (j-i:ℝ) := by
  have h' (z : ℝ) (hz : 0 < z) :
      HasDerivAt (fun t => f (t+1) - f t) (g (z+1)-g z) z :=
    ((hf _ (by linarith : 0 < z+1)).comp_add_const z 1).sub (hf z hz)
  obtain ⟨t, ht, he⟩ := diff_mvt (g := fun z => g (z+1)-g z) hi (by exact_mod_cast hij : (i:ℝ) ≤ j) h'
  obtain ⟨z, hz, he'⟩ := diff_mvt (hi.trans_le ht.1) (by linarith : t ≤ t+1) hg
  refine ⟨z, ⟨ht.1.trans hz.1, hz.2.trans (by linarith [ht.2])⟩, ?_⟩
  unfold step sample
  push_cast
  simp only [he', add_sub_cancel_left, mul_one] at he
  exact he

/-- The numerical constants allow the entire interval [M/64,500M] at
once. They are deliberately loose to make scale comparisons uniform. -/
structure Smooth (M A : ℝ) (f : ℝ → ℝ) where
  g : ℝ → ℝ
  h : ℝ → ℝ
  k : ℝ → ℝ
  d₁ : ∀ z : ℝ, 0 < z → HasDerivAt f (g z) z
  d₂ : ∀ z : ℝ, 0 < z → HasDerivAt g (h z) z
  d₃ : ∀ z : ℝ, 0 < z → HasDerivAt h (k z) z
  first : ∀ z : ℝ, M/64 ≤ z → z ≤ 501*M →
    A/(10^20*M) ≤ -g z ∧ -g z ≤ 10^20*A/M
  second : ∀ z : ℝ, M/64 ≤ z → z ≤ 501*M →
    A/(10^20*M^2) ≤ h z ∧ h z ≤ 10^20*A/M^2
  third : ∀ z : ℝ, M/64 ≤ z → z ≤ 501*M →
    A/(10^20*M^3) ≤ -k z ∧ -k z ≤ 10^20*A/M^3

namespace Smooth

variable {M A : ℝ} {f : ℝ → ℝ} {L : Finset ℤ} (s : Smooth M A f)
include s

theorem first_step (hm : 1 ≤ M) (hl : Inside M L) (i : ℤ) (hi : i ∈ L) :
    A/(10^20*M) ≤ -step (sample f) i ∧ -step (sample f) i ≤ 10^20*A/M := by
  obtain ⟨a,b⟩ := hl i hi
  obtain ⟨z, hz, e⟩ := step_mvt (i := i) s.d₁ (by linarith)
  rw [e]
  exact s.first z (a.trans hz.1) (by linarith [hz.2])

theorem second_step (hm : 1 ≤ M) (hl : Inside M L)
    (i : ℤ) (hi : i ∈ L) (j : ℤ) (hj : j ∈ L) (hij : i ≤ j) :
    A/(10^20*M^2) * (j-i:ℝ) ≤ step (sample f) j - step (sample f) i ∧
    step (sample f) j - step (sample f) i ≤ 10^20*A/M^2 * (j-i:ℝ) := by
  have a := (hl i hi).1
  obtain ⟨z, hz, e⟩ := second_mvt s.d₁ s.d₂ (by linarith) hij
  obtain ⟨u,v⟩ := s.second z (a.trans hz.1) (by linarith [hz.2, (hl j hj).2])
  have hp : 0 ≤ (j-i:ℝ) := sub_nonneg.mpr (by exact_mod_cast hij)
  rw [e]
  exact ⟨mul_le_mul_of_nonneg_right u hp, mul_le_mul_of_nonneg_right v hp⟩

theorem third_step (hm : 1 ≤ M) (hl : Inside M L) (r : ℤ) (hr : 0 < (r:ℝ))
    (i : ℤ) (hi : i ∈ overlap L r) (j : ℤ) (hj : j ∈ overlap L r) (hij : i ≤ j) :
    let p := fun n => sample f n - sample f (n+r)
    A/(10^20*M^3)*r * (j-i:ℝ) ≤ step p j - step p i ∧
      step p j - step p i ≤ 10^20*A/M^3*r * (j-i:ℝ) := by
  have a := (hl i (mem_filter.mp hi).1).1
  have b := (hl (j+r) (mem_filter.mp hj).2).2
  rw [Int.cast_add] at b
  have h₁ (z : ℝ) (hz : 0 < z) :
      HasDerivAt (fun t => f t - f (t+r)) (s.g z - s.g (z+r)) z :=
    (s.d₁ z hz).sub ((s.d₁ _ (by linarith : 0 < z+r)).comp_add_const z r)
  have h₂ (z : ℝ) (hz : 0 < z) :
      HasDerivAt (fun t => s.g t - s.g (t+r)) (s.h z - s.h (z+r)) z :=
    (s.d₂ z hz).sub ((s.d₂ _ (by linarith : 0 < z+r)).comp_add_const z r)
  obtain ⟨t, ht, e⟩ := second_mvt (g := fun z => s.g z - s.g (z+r))
    (h := fun z => s.h z - s.h (z+r)) h₁ h₂ (by linarith) hij
  obtain ⟨z, hz, he⟩ := diff_mvt (by linarith [ht.1] : 0 < t) (by linarith : t ≤ t+r) s.d₃
  rw [add_sub_cancel_left] at he
  obtain ⟨u,v⟩ := s.third z (by linarith [ht.1,hz.1]) (by linarith [ht.2,hz.2])
  have hp : 0 ≤ (j-i:ℝ) := sub_nonneg.mpr (by exact_mod_cast hij)
  have hp' : s.h t - s.h (t+r) = -s.k z * r := by linarith
  dsimp only [step, sample] at e ⊢
  push_cast at e ⊢
  rw [hp'] at e
  rw [e]
  exact ⟨mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right u hr.le) hp,
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right v hr.le) hp⟩

end Smooth
end GaussCircle.Cubic
