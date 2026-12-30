module

public import GaussCircle.Parameters

/-! The numerical side conditions for the two sieves, the cubic estimate,
and the adjusted lengths. All constants here are exact rationals in ℝ. -/
@[expose] public noncomputable section
namespace GaussCircle

def wangPower (p m : ℝ) : ℝ :=
  max (max ((1 + 4*p + 5*m + 6*ξ p)/30) ((1 + 3*p + 6*ξ p)/20)) (ξ p - p/2)

def sievePower (p m : ℝ) : ℝ :=
  max (max ((1 + 9*p + 5*m)/30) ((1 + 9*p + 5*d₆ p/6)/22))
    (max ((1 + 10*p + 11*m)/42) (ξ p - p/2))

theorem wang_le {p m : ℝ} (hp : p ≤ 9/14) (hm : m ≤ 1/2)
    (hor : m ≤ 0.4946 ∨ p ≤ 0.639) : wangPower p m ≤ θ := by
  unfold wangPower θ ξ
  rw [max_le_iff, max_le_iff]
  rcases hor with h | h <;> constructor <;> try constructor
  all_goals linarith

/-- Hypotheses for the power comparisons in the application of Lemma 6.
Here j = log_T J and d₆ denotes the exponent of Δ. -/
def SieveRange (p m : ℝ) : Prop :=
  let j := ξ p - m
  0 < d₆ p ∧ d₆ p < j ∧ d₅ p m < 0 ∧
    0 < d₅ p m + 12*j/5 - 4*d₆ p/15 ∧ 0 < j + d₅ p m/4 - d₆ p/6

theorem sieve_range {p m : ℝ} (lo : 0.639 ≤ p) (hi : p ≤ 9/14)
    (ml : 0.4946 ≤ m) (mh : m ≤ 1/2) : SieveRange p m := by
  unfold SieveRange d₅ d₆ ξ
  dsimp only
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

theorem sieve_le {p m : ℝ} (hp : p ≤ 9/14) (hm : m ≤ 1/2) : sievePower p m ≤ θ := by
  unfold sievePower d₆ ξ θ
  simp only [max_le_iff]
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

def x (p m : ℝ) := 3*p/4 - m
def lam (p m : ℝ) := 2*p - 3*m
def qStar (p m : ℝ) := 12 - 2*max (lam p m) 0 / x p m

/-- Second exponent of (46) after the pair count on page 29. -/
def pairPower (p m : ℝ) :=
  p/2 - (47*p/28 - 2*m - max (-(lam p m)) 0) / qStar p m

theorem pair_identity {p m : ℝ} (lo : 9/14 ≤ p) (mh : m ≤ m₀ p) :
    pairPower p m = cubic p m := by
  unfold m₀ θ at mh
  have hx : 0 < x p m := by unfold x; linarith
  have hd : 0 < 5*p - 6*m := by linarith
  unfold pairPower qStar cubic
  split
  · have hl : 0 ≤ lam p m := by unfold lam; linarith
    rw [max_eq_left hl, max_eq_right (neg_nonpos.mpr hl)]
    have he : 12 - 2 * lam p m / x p m = (5*p - 6*m) / x p m := by
      field_simp
      unfold x lam
      ring
    rw [he, div_div_eq_mul_div]
    generalize hd' : 5*p - 6*m = d at hd ⊢
    field_simp
    rw [← hd']
    unfold x
    ring
  · have hl : lam p m ≤ 0 := by unfold lam; linarith
    rw [max_eq_right hl, max_eq_left (neg_nonneg.mpr hl), mul_zero, zero_div, sub_zero]
    unfold lam
    ring

def rExp (p m u : ℝ) := (3*m - n p m u - 1)/2

/-- The common requirements from §7.4. The last comparison is the weakened
one in the draft. The stricter inequality is proved for orders eight and twelve. -/
def Adjusted (p m u : ℝ) : Prop :=
  let R := rExp p m u
  let N := n p m u
  1/10 < N ∧ 0 < R ∧ R < h p m ∧ h p m < N ∧ N < m ∧ h p m < 2*R ∧
    h p m + 3*N + 1 < 4*m ∧ w p u < N - R ∧ 0 < w p u ∧
    (0 < u → 2*h p m + 3*N ≤ m + 4*R)

theorem adjusted {p m : ℝ} (lo : 9/14 ≤ p) (hi : p ≤ 29/42)
    (hz : z p m ≤ edge p) : Adjusted p m (max (z p m) 0) := by
  unfold z edge at hz
  unfold Adjusted rExp n h w z
  dsimp only
  rw [max_def]
  split <;> refine ⟨by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith, by linarith, by linarith, ?_⟩ <;>
    intro hu <;> linarith

theorem stronger {p m u : ℝ} (hi : p ≤ 0.6702) (hu : u ≤ edge p) :
    2*w p u < n p m u - rExp p m u := by
  unfold edge at hu
  unfold w rExp n
  linarith

theorem eighth_range {p u : ℝ} (lo : 0.658 ≤ p) (hi : p ≤ 0.6702)
    (hu : u ≤ edge p) : (10/3)*w p u < y p u ∧ y p u < (51/10)*w p u := by
  unfold edge at hu
  unfold w y
  constructor <;> linarith

end GaussCircle
