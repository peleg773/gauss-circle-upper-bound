module

public import GaussCircle.Descent

/-! The finite sum over dyads and the six steps in (34). -/
@[expose] public noncomputable section
namespace GaussCircle.Envelope.Recurrence

variable {ι : Type*} [Fintype ι] {m : Moments ι} {W s τ η x d : ℝ} {j q : ℕ}

/-- The six applications of (34) have n = 1, 2, 3 completed steps. -/
def cost (τ η : ℝ) (n : ℕ) := (3 + (n:ℝ))*τ + (3 + 5*(n:ℝ))*η

variable (R : Recurrence m W s τ η) (T : Terminal m W s τ η) (h : Scale W s τ η)
include R T h

/-- One step of (34). The five η losses are for the rectangle,
adding its two pieces, counting dyads, adding the small scales
and the implicit factor in (30). -/
theorem step {n : ℕ} (row : Row s j x d) (hq : Order q) (hq' : q ≤ 8)
    (same : m.total j (q+2) ≤ W ^ (power s (q+2) - d + cost τ η n))
    (lower : m.total j q ≤ W ^ (power s q - d + cost τ η n)) :
    m.total (j-1) (q+2) ≤ W ^ (power s (q+2) - (d + (branch s j - x)) + cost τ η (n+1)) := by
  have hj := row.index
  have hj₁ : 1 ≤ j := by omega
  have hj₃ : j ≤ 3 := by omega
  have hg : 3*τ + 3*η ≤ cost τ η n := by
    unfold cost
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) h.t,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) n) h.loss]
  let A := power s (q+2) - (d + (branch s j - x)) + cost τ η n + τ + η + η
  let S := (R.scales j).filter (x ≤ ·)
  have hc : (S.card : ℝ) ≤ W ^ η :=
    le_trans (by exact_mod_cast Finset.card_filter_le (R.scales j) (x ≤ ·)) (R.size j hj₁ hj₃)
  have hsum :
      (∑ r ∈ S, W ^ (r - branch s j) * (m.grid j).avg (fun i => R.N j r i * m.Z j q i)) ≤
      W ^ (A + η) := by
    refine (Finset.sum_le_card_nsmul _ _ (W ^ A) ?_).trans ?_
    · intro r hr
      obtain ⟨hr',hr''⟩ := Finset.mem_filter.mp hr
      exact R.dyad T h row hq hq' hr'' hr' hg lower
    · rw [nsmul_eq_mul, Real.rpow_add h.pos A η, mul_comm]
      exact mul_le_mul_of_nonneg_left hc (Real.rpow_nonneg h.pos.le _)
  have hsmall : W ^ (x - branch s j) * m.total j (q+2) ≤ W ^ (A + η) := by
    refine (mul_le_mul_of_nonneg_left same (Real.rpow_nonneg h.pos.le _)).trans ?_
    rw [← Real.rpow_add h.pos]
    apply Real.rpow_le_rpow_of_exponent_le h.base
    dsimp [A]
    linarith [h.t,h.loss]
  refine (R.envelope j hj₁ hj₃ q hq hq' x row.cut.1 row.cut.2).trans ?_
  refine (mul_le_mul_of_nonneg_left (h.add hsmall hsum) (Real.rpow_nonneg h.pos.le η)).trans_eq ?_
  rw [← Real.rpow_add h.pos]
  congr 1
  dsimp [A,cost]
  push_cast
  ring

/-- The full triangle of retained moments in (34). -/
theorem iteration {a b c : ℝ} (cuts : momentBudget s a b c) :
    let d₃ := s/3 - c
    let d₂ := d₃ + (2*s/3 - b)
    (∀ q, q = 6 ∨ q = 8 ∨ q = 10 →
      m.total 2 q ≤ W ^ (power s q - d₃ + cost τ η 1)) ∧
    (∀ q, q = 8 ∨ q = 10 →
      m.total 1 q ≤ W ^ (power s q - d₂ + cost τ η 2)) ∧
    m.total 0 10 ≤ W ^ (power s 10 - (d₂ + (s - a)) + cost τ η 3) := by
  obtain ⟨row₃, row₂, row₁⟩ := rows cuts
  have ht {k : ℕ} (hk : Order k) :
      m.total 3 k ≤ W ^ (power s k - 0 + cost τ η 0) := by
    refine (T.terminal h hk).trans (Real.rpow_le_rpow_of_exponent_le h.base ?_)
    simp only [cost, Nat.cast_zero]
    linarith [h.loss]
  have t₄ := ht (k := 4) (by unfold Order; simp [Nat.even_iff])
  have t₆ := ht (k := 6) (by unfold Order; simp [Nat.even_iff])
  have t₈ := ht (k := 8) (by unfold Order; simp [Nat.even_iff])
  have t₁₀ := ht (k := 10) (by unfold Order; simp [Nat.even_iff])
  have h₆ := R.step T h row₃ (q := 4) (by unfold Order; simp [Nat.even_iff]) (by decide) t₆ t₄
  have h₈ := R.step T h row₃ (q := 6) (by unfold Order; simp [Nat.even_iff]) (by decide) t₈ t₆
  have h₁₀ := R.step T h row₃ (q := 8) (by unfold Order; simp [Nat.even_iff]) (by decide) t₁₀ t₈
  simp only [zero_add] at h₆ h₈ h₁₀
  have h₈' := R.step T h row₂ (q := 6) (by unfold Order; simp [Nat.even_iff]) (by decide) h₈ h₆
  have h₁₀' := R.step T h row₂ (q := 8) (by unfold Order; simp [Nat.even_iff]) (by decide) h₁₀ h₈
  rw [add_comm (2*s/3 - b)] at row₁
  have h₁₀'' := R.step T h row₁ (q := 8) (by unfold Order; simp [Nat.even_iff]) (by decide) h₁₀' h₈'
  refine ⟨?_, ?_, h₁₀''⟩
  · rintro q (rfl | rfl | rfl)
    · exact h₆
    · exact h₈
    · exact h₁₀
  · rintro q (rfl | rfl)
    · exact h₈'
    · exact h₁₀'

/-- Global normalized retained tenth moment, with t = W ^ τ.
No cutoff choices or exponent checks remain as hypotheses. -/
theorem tenth :
    m.total 0 10 ≤ W ^ (momentLoss s + 6*τ + 18*η) := by
  obtain ⟨a,b,c,hcuts⟩ := cutoffs h.lo h.hi
  have hi := (R.iteration T h hcuts).2.2
  refine hi.trans_eq ?_
  rw [← hcuts.2.2.2.2.2.2.2]
  congr 1
  unfold power cost
  push_cast
  ring

/-- Tenth root in the normalization of Proposition 2 for the retained sum. -/
theorem retained {t : ℝ} (ht : t = W ^ τ) :
    (m.total 0 10) ^ (1/10 : ℝ) ≤ t * W ^ (momentLoss s/10 + 9*η/5) := by
  have hp := (m.grid 0).pos (m.nonneg 0 10)
  refine (Real.rpow_le_rpow hp (R.tenth T h) (show (0:ℝ) ≤ 1/10 by norm_num)).trans ?_
  rw [← Real.rpow_mul h.pos.le, ht, ← Real.rpow_add h.pos]
  exact Real.rpow_le_rpow_of_exponent_le h.base (by linarith [h.t])

end GaussCircle.Envelope.Recurrence
