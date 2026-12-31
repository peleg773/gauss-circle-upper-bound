module

public import GaussCircle.Parameters

/-! Section 5.5, power comparisons in (30)–(34).
These are estimates of real exponents, independent of the analytic validity
of the envelope recurrence. In each row, the factor t has been removed. -/
@[expose] public noncomputable section
namespace GaussCircle

def firstRow (s a : ℝ) : Prop :=
  1 - 3*a ≤ s ∧ 1 - s - 2*a ≤ s ∧ 2 - 2*s - 4*a ≤ s ∧ 1 - 5*a ≤ s ∧
  3/2 - 11*a/2 ≤ s ∧ 2 - 3*s/2 - 9*a/2 ≤ s

/-- b is the cutoff exponent, u is the width exponent vⱼ,
and d is the sum of the later savings. -/
def laterRow (s b u d : ℝ) : Prop :=
  1 + 3*s - 3*u/2 - 6*b ≤ s ∧ 2 - 3*s/2 - u/2 - 4*b ≤ s ∧
  2 - 3*u/2 - 4*b ≤ s ∧ 1 - 5*b ≤ s ∧
  2/3 - 2*b + max (1 - u - 2*b) 0 / 3 + d ≤ s

def upperRows (s a b c : ℝ) : Prop :=
  2 - s - s ≤ 5*a ∧ 2 - 5*s/3 - s ≤ 5*b ∧ 2 - 2*s - s ≤ 5*c ∧
  1 - 3*a ≤ s ∧ 1 - s - 2*a ≤ s ∧
  1 ≤ 5*s/3 + 2*s/3 + b ∧ 1 ≤ 2*s + s/3 + c ∧
  2*(2/3 - s) + (2*s/3 - b) + (s/3 - c) ≤ s

def momentBudget (s a b c : ℝ) : Prop :=
  0 ≤ a ∧ a < s ∧ 0 ≤ b ∧ b < 2*s/3 ∧ 0 ≤ c ∧ c < s/3 ∧
  (if s ≤ 1/2 then firstRow s a ∧ laterRow s b (5*s/3) (s/3 - c) ∧ laterRow s c (2*s) 0
   else upperRows s a b c) ∧
  max (2 - 4*s) 0 + 3*s - ((s - a) + (2*s/3 - b) + (s/3 - c)) = momentLoss s

theorem lower_cutoffs {s : ℝ} (lo : 0.434 ≤ s) (hi : s ≤ 1/2) :
    momentBudget s 0.204 0.139 0.121 := by
  unfold momentBudget momentLoss
  rw [ite_eq_left hi, ite_eq_left hi, max_eq_left (by linarith : 0 ≤ 2 - 4*s)]
  unfold firstRow laterRow
  rw [max_eq_right (by linarith : 1 - 5*s/3 - 2*0.139 ≤ 0),
    max_eq_right (by linarith : 1 - 2*s - 2*0.121 ≤ 0)]
  repeat' apply And.intro
  all_goals linarith

theorem upper_cutoffs {s : ℝ} (lo : 1/2 < s) (hi : s ≤ 0.62) :
    momentBudget s ((2 - 2*s)/5)
      (max ((2 - 8*s/3)/5) (4/3 - 2*s - (2 - 3*s)/5)) ((2 - 3*s)/5) := by
  unfold momentBudget momentLoss
  rw [ite_eq_right lo.not_ge, ite_eq_right lo.not_ge, max_eq_right (by linarith : 2 - 4*s ≤ 0)]
  unfold upperRows
  rcases le_total ((2 - 8*s/3)/5) (4/3 - 2*s - (2 - 3*s)/5) with a | a
  · rw [max_eq_right a, max_eq_right (by linarith : 6/5 - 8*s/15 ≤ 26/15 - 7*s/5)]
    repeat' apply And.intro
    all_goals linarith
  · rw [max_eq_left a, max_eq_left (by linarith : 26/15 - 7*s/5 ≤ 6/5 - 8*s/15)]
    repeat' apply And.intro
    all_goals linarith

theorem cutoffs {s : ℝ} (lo : 0.434 ≤ s) (hi : s ≤ 0.62) :
    ∃ a b c, momentBudget s a b c := by
  rcases le_or_gt s (1/2) with h | h
  · exact ⟨_, _, _, lower_cutoffs lo h⟩
  · exact ⟨_, _, _, upper_cutoffs h hi⟩

end GaussCircle
