module

public import GaussCircle.Moment

/-! The scale k = W ^ r in (30). Compare the full range x ≤ r ≤ bⱼ
with the chosen cutoff K = W ^ x, separately for each term in
(29), (32), (33) and the exceptional part of (31). -/
@[expose] public noncomputable section
namespace GaussCircle.Envelope

def width (s : ℝ) (j : ℕ) := if j = 1 then s else if j = 2 then 5*s/3 else 2*s

def branch (s : ℝ) (j : ℕ) := if j = 1 then s else if j = 2 then 2*s/3 else s/3

/-- Largest exponent in the main part of Nⱼ after taking out t.
For (32) the term M / (k⁵ Hs) has exponent 1 - 5r. -/
def main (s : ℝ) (j : ℕ) (r : ℝ) : ℝ :=
  let u := width s j
  if s ≤ 1/2 then
    if j = 1 then
      max 0 (max (1 - 3*r) (max (1 - s - 2*r) (max (2 - 2*s - 4*r)
        (max (1 - 5*r) (max (3/2 - 11*r/2) (2 - 3*s/2 - 9*r/2))))))
    else
      max 0 (max (1 + 3*s - 3*u/2 - 6*r) (max (2 - 3*s/2 - u/2 - 4*r)
        (max (2 - 3*u/2 - 4*r) (1 - 5*r))))
  else
    if j = 1 then max 0 (max (1 - 3*r) (max (1 - s - 2*r) (2 - s - 5*r)))
    else max 0 (2 - u - 5*r)

/-- Exponent in the first-moment estimate for E, apart from t. -/
def excess (s : ℝ) (j : ℕ) (r : ℝ) := max (1 - width s j - 2*r) 0

/-- L³ exponent obtained by using the pointwise bound twice and
the first-moment bound once. -/
def cube (s : ℝ) (j : ℕ) (r : ℝ) := 2/3 - 2*r + excess s j r / 3

/-- d is the sum of the savings at the strictly finer levels.
In each comparison r - x accounts for the factor k/Kⱼ. -/
structure Row (s : ℝ) (j : ℕ) (x d : ℝ) : Prop where
  index : j = 1 ∨ j = 2 ∨ j = 3
  cut : 0 ≤ x ∧ x < branch s j
  ordinary : ∀ r, x ≤ r → r ≤ branch s j → r - x + main s j r ≤ s
  small : j ≠ 1 → s ≤ 1/2 → ∀ r, x ≤ r → r - x + cube s j r + d ≤ s
  large : j ≠ 1 → 1/2 < s → ∀ r, x ≤ r → r ≤ branch s j →
    r - x + excess s j r + 2*(2/3 - s) + d ≤ s

variable {s a b c x d : ℝ}

theorem first (h : momentBudget s a b c) (d : ℝ) : Row s 1 a d := by
  obtain ⟨ha, ha', _, _, _, _, rows, _⟩ := h
  refine ⟨Or.inl rfl, ⟨ha, ha'⟩, ?_, fun h => (h rfl).elim, fun h => (h rfl).elim⟩
  intro r hr hr'
  change r ≤ s at hr'
  rw [show r - a + main s 1 r ≤ s ↔ main s 1 r ≤ s - (r - a) by constructor <;> intro <;> linarith]
  split at rows
  · rename_i hs
    obtain ⟨⟨h₁, h₂, h₃, h₄, h₅, h₆⟩, _⟩ := rows
    simp only [main, ite_eq_left hs, ↓reduceIte, max_le_iff]
    repeat' apply And.intro
    all_goals linarith
  · rename_i hs
    obtain ⟨h₁, _, _, h₂, h₃, _⟩ := rows
    simp only [main, ite_eq_right hs, ↓reduceIte, max_le_iff]
    repeat' apply And.intro
    all_goals linarith

theorem later {j : ℕ} (hj : j = 2 ∨ j = 3) (hx : 0 ≤ x) (hx' : x < branch s j)
    (hb : branch s j ≤ s)
    (lower : s ≤ 1/2 → laterRow s x (width s j) d)
    (upper : 1/2 < s → 2 - width s j - s ≤ 5*x ∧ 1 ≤ width s j + branch s j + x ∧
      2*(2/3 - s) + (branch s j - x) + d ≤ s) :
    Row s j x d := by
  have hj' : j ≠ 1 := by omega
  refine ⟨Or.inr hj, ⟨hx,hx'⟩, ?_, ?_, ?_⟩
  · intro r hr hr'
    rw [show r - x + main s j r ≤ s ↔ main s j r ≤ s - (r - x) by constructor <;> intro <;> linarith]
    rcases le_or_gt s (1/2) with hs | hs
    · obtain ⟨h₁, h₂, h₃, h₄, _⟩ := lower hs
      simp only [main, ite_eq_left hs, ite_eq_right hj', max_le_iff]
      repeat' apply And.intro
      all_goals linarith
    · have h₁ := (upper hs).1
      simp only [main, ite_eq_right hs.not_ge, ite_eq_right hj', max_le_iff]
      constructor <;> linarith
  · intro _ hs r hr
    have h₁ := (lower hs).2.2.2.2
    have hm := max_le_max (show 1 - width s j - 2*r ≤ 1 - width s j - 2*x by linarith)
      (le_refl (0:ℝ))
    unfold cube excess
    linarith
  · intro _ hs r hr hr'
    obtain ⟨_, h₁, h₂⟩ := upper hs
    unfold excess
    rw [max_def]
    split <;> linarith

/-- The same three cutoffs work for every one of the six
(j,q) transitions. -/
theorem rows (h : momentBudget s a b c) :
    Row s 3 c 0 ∧ Row s 2 b (s/3 - c) ∧ Row s 1 a ((2*s/3 - b) + (s/3 - c)) := by
  refine ⟨?_, ?_, first h _⟩
  · obtain ⟨ha, ha', hb, hb', hc, hc', hr, _⟩ := h
    apply later (Or.inr rfl) hc hc' (show s/3 ≤ s by linarith)
    · intro hs
      rw [ite_eq_left hs] at hr
      exact hr.2.2
    · intro hs
      rw [ite_eq_right hs.not_ge] at hr
      obtain ⟨_, _, h₁, _, _, _, h₂, h₃⟩ := hr
      refine ⟨h₁, h₂, ?_⟩
      change 2*(2/3 - s) + (s/3 - c) + 0 ≤ s
      linarith
  · obtain ⟨ha, ha', hb, hb', hc, hc', hr, _⟩ := h
    apply later (Or.inl rfl) hb hb' (show 2*s/3 ≤ s by linarith)
    · intro hs
      rw [ite_eq_left hs] at hr
      exact hr.2.1
    · intro hs
      rw [ite_eq_right hs.not_ge] at hr
      obtain ⟨_, h₁, _, _, _, h₂, _, h₃⟩ := hr
      exact ⟨h₁, h₂, h₃⟩

end GaussCircle.Envelope
