module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! Exact real exponents in Sections 1, 2 and 7 of the draft.
The letters z, w, y denote exponents, not lengths. -/
@[expose] public noncomputable section
namespace GaussCircle

def θ : ℝ := 13 / 42
def h (p m : ℝ) := m + p - 1
def z (p m : ℝ) := 5 - p - 10*m
def edge (p : ℝ) := 3 * (8*p - 5) / 16
def ξ (p : ℝ) := (11*p + 1) / 15
def d₅ (p m : ℝ) := 5*m - 4*p
def d₆ (p : ℝ) := 6 * ξ p - 5*p
def m₀ (p : ℝ) := (14 - 4*p - 27*θ) / 7

/-- Equation (48), with u = z₊. -/
def n (p m u : ℝ) := m - 2*p/5 - u/15
def w (p u : ℝ) := 4*p/5 - 1/2 - u/30
def y (p u : ℝ) := p/5 - 2*u/15
def v (p u : ℝ) := y p u / (6 * w p u)

/-- The two pieces of the local moment from Proposition 2. -/
def momentLoss (s : ℝ) : ℝ :=
  if s ≤ 1/2 then 2.464 - 3*s else max (6/5 - 8*s/15) (26/15 - 7*s/5)

def cubic (p m : ℝ) : ℝ :=
  if 3*m ≤ 2*p then 125*p/504 + m/3 + p^2 / (1008*(5*p - 6*m))
  else 65*p/336 + 5*m/12

def twelve (p u : ℝ) := 5/12 - p/6 + max (6*w p u - y p u) 0 / 12
def eight (p u : ℝ) := 3/8 - p/10 - u/60 +
  max (3*p/2 - 1) 0 / 4 + max (119*p/80 - 1 + u/120) 0 / 8
def ten (p u : ℝ) := 2/5 - 7*p/50 - u/150 + w p u * momentLoss (v p u) / 10

theorem meeting :
    (1 + 9*(9/14 : ℝ) + 5*(1/2))/30 = θ ∧ 5/12 - (9/14 : ℝ)/6 = θ := by
  unfold θ
  constructor <;> norm_num

/-- The branch-III case of Lemma 8. Bounding the quotient by 1/1000
suffices throughout the larger rectangle and avoids a convexity argument. -/
theorem cubic_lt {p m : ℝ} (lo : 9/14 ≤ p) (hi : p ≤ 29/42)
    (hm : m ≤ m₀ p) : cubic p m < θ := by
  unfold m₀ θ at hm
  unfold cubic θ
  split
  · have hd : 0 < 1008*(5*p - 6*m) := by linarith
    have hq : p^2 / (1008*(5*p - 6*m)) ≤ 1/1000 := by
      apply (div_le_iff₀ hd).mpr
      nlinarith [mul_nonneg (sub_nonneg.mpr hi) (show 0 ≤ p by linarith)]
    linarith
  · linarith

theorem twelve_le {p u : ℝ} (lo : 9/14 ≤ p) (hi : p ≤ 0.658) (hu : 0 ≤ u) :
    twelve p u ≤ θ := by
  unfold twelve w y θ
  rcases le_total (6*(4*p/5 - 1/2 - u/30) - (p/5 - 2*u/15)) 0 with a | a
  · rw [max_eq_right a]; linarith
  · rw [max_eq_left a]; linarith

theorem eight_lt {p u : ℝ} (lo : 0.658 ≤ p) (hi : p ≤ 0.6702) (hu : 0 ≤ u) :
    eight p u < θ := by
  unfold eight θ
  rw [max_def, max_def]
  split_ifs <;> linarith

/-- Strict margins for the exponents defining the tenth moment on (44). -/
theorem tenth_range {p u : ℝ} (lo : 0.6702 ≤ p) (hi : p ≤ 29/42)
    (hu : 0 ≤ u) (hub : p + u ≤ 5/7) :
    0 < w p u ∧ 0.434 < v p u ∧ v p u < 0.62 := by
  have hw : 0 < 6*w p u := by unfold w; linarith
  unfold v
  refine ⟨by linarith, (lt_div_iff₀ hw).mpr ?_, (div_lt_iff₀ hw).mpr ?_⟩ <;>
    unfold y w <;> linarith

theorem ten_lt {p u : ℝ} (lo : 0.6702 ≤ p) (hi : p ≤ 29/42)
    (hu : 0 ≤ u) (hub : p + u ≤ 5/7) : ten p u < θ := by
  have hw := (tenth_range lo hi hu hub).1
  have hv : w p u * v p u = y p u / 6 := by
    unfold v
    field_simp
  unfold ten θ momentLoss
  rw [max_def]
  unfold y at hv
  split_ifs <;> unfold w at hv ⊢ <;> linarith

end GaussCircle
