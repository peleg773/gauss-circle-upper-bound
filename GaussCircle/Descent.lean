module

public import GaussCircle.Envelope
public import GaussCircle.EnvelopeRows

/-! The descending induction (30)–(34). Scales are indexed by their
base-W exponents. The factor k/Bⱼ is applied to the *weighted* cap
average, before summation over scales. -/
@[expose] public noncomputable section
namespace GaussCircle.Envelope

variable {ι : Type*} [Fintype ι] {m : Moments ι} {W s τ η x d r g : ℝ} {j q : ℕ}

/-- The exceptional summand in (31), with L = tW. The first level
uses the crude rectangle estimate, so has no exceptional part. -/
structure Exceptional (m : Moments ι) (W s τ η : ℝ) (j : ℕ) (r : ℝ) (E : ι → ℝ) : Prop where
  pos : ∀ i, 0 ≤ E i
  first : j = 1 → ∀ i, E i = 0
  point : ∀ i, E i ≤ W ^ (η + τ + 1 - 3*r)
  mean : (m.grid j).avg E ≤ W ^ (η + τ + excess s j r)

/-- Input (30) together with the rectangle bounds (29), (31)–(33).
The scales are the exponents log_W k of the dyads. Constants and
rounding of the lengths are included in the indicated losses. -/
structure Recurrence (m : Moments ι) (W s τ η : ℝ) where
  scales : ℕ → Finset ℝ
  N : ℕ → ℝ → ι → ℝ
  size : ∀ j, 1 ≤ j → j ≤ 3 → ((scales j).card : ℝ) ≤ W ^ η
  top : ∀ j, 1 ≤ j → j ≤ 3 → ∀ r ∈ scales j, r ≤ branch s j
  rectangle : ∀ j, 1 ≤ j → j ≤ 3 → ∀ r ∈ scales j,
    ∃ E, Exceptional m W s τ η j r E ∧ ∀ i, N j r i ≤ W ^ (η + τ + main s j r) + E i
  envelope : ∀ j, 1 ≤ j → j ≤ 3 → ∀ q, Order q → q ≤ 8 →
    ∀ x, 0 ≤ x → x < branch s j →
    m.total (j-1) (q+2) ≤ W ^ η * (W ^ (x - branch s j) * m.total j (q+2) +
      ∑ r ∈ (scales j).filter (x ≤ ·), W ^ (r - branch s j) *
        (m.grid j).avg (fun i => N j r i * m.Z j q i))

theorem power_succ (s : ℝ) (q : ℕ) : power s (q+2) = power s q + s := by
  unfold power
  push_cast
  ring

namespace Exceptional

variable {E : ι → ℝ} (e : Exceptional m W s τ η j r E) (h : Scale W s τ η)
include e h

/-- Interpolation of the L¹ and L∞ bounds from (31). -/
theorem third :
    ((m.grid j).avg (fun i => E i ^ 3)) ^ (1/3 : ℝ) ≤ W ^ (η + τ + cube s j r) := by
  have ht : (m.grid j).avg (fun i => E i ^ 3) ≤
      (W ^ (η + τ + 1 - 3*r)) ^ 2 * W ^ (η + τ + excess s j r) := by
    calc
      _ ≤ (m.grid j).avg (fun i => (W ^ (η + τ + 1 - 3*r)) ^ 2 * E i) := by
        apply Weights.mono
        intro i
        rw [show E i ^ 3 = E i ^ 2 * E i by ring]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (e.pos i) (e.point i) _) (e.pos i)
      _ ≤ _ := by
        rw [Weights.scale]
        exact mul_le_mul_of_nonneg_left e.mean (sq_nonneg _)
  have hp := (m.grid j).pos fun i => pow_nonneg (e.pos i) 3
  refine (Real.rpow_le_rpow hp ht (show (0:ℝ) ≤ 1/3 by norm_num)).trans_eq ?_
  rw [← Real.rpow_mul_natCast h.pos.le, ← Real.rpow_add h.pos, ← Real.rpow_mul h.pos.le]
  congr 1
  unfold cube
  push_cast
  ring

/-- The exceptional contribution to a single large dyad.
For small s use Hölder with (26), and for large s use (31) in
the first power with the pointwise terminal bound. -/
theorem weighted (T : Terminal m W s τ η) (row : Row s j x d)
    (hq : Order q) (hq' : q ≤ 8) (hr : x ≤ r) (hr' : r ≤ branch s j)
    (hg : 3*τ + 3*η ≤ g) :
    W ^ (r - branch s j) * (m.grid j).avg (fun i => E i * m.Z j q i) ≤
      W ^ (power s (q+2) - (d + (branch s j - x)) + g + τ + η) := by
  have hp := Real.rpow_pos_of_pos h.pos (r - branch s j)
  by_cases hj : j = 1
  · simp only [Weights.avg, e.first hj, zero_mul, Finset.sum_const_zero, mul_zero]
    exact Real.rpow_nonneg h.pos.le _
  have hj' := row.index.resolve_left hj
  rw [power_succ]
  rcases le_or_gt s (1/2) with hs | hs
  · have hh := (m.grid j).holder e.pos (m.nonneg j q)
    have hz := (m.grid j).pos fun i => Real.rpow_nonneg (m.nonneg j q i) (3/2 : ℝ)
    have hm := mul_le_mul (e.third h) (T.three_halves h hj' hq hq')
      (Real.rpow_nonneg hz (2/3 : ℝ)) (Real.rpow_nonneg h.pos.le _)
    refine (mul_le_mul_of_nonneg_left (hh.trans hm) hp.le).trans ?_
    rw [← Real.rpow_add h.pos, ← Real.rpow_add h.pos]
    exact Real.rpow_le_rpow_of_exponent_le h.base (by linarith [row.small hj hs r hr])
  · have hz := Real.rpow_nonneg h.pos.le (power s q + 2*(2/3 - s) + τ + 2*η)
    have hm : (m.grid j).avg (fun i => E i * m.Z j q i) ≤
        W ^ (power s q + 2*(2/3 - s) + τ + 2*η) * W ^ (η + τ + excess s j r) := by
      calc
        _ ≤ (m.grid j).avg (fun i => W ^ (power s q + 2*(2/3 - s) + τ + 2*η) * E i) := by
          apply Weights.mono
          intro i
          rw [mul_comm (E i)]
          exact mul_le_mul_of_nonneg_right (T.uniform h hs hj' hq hq' i) (e.pos i)
        _ ≤ _ := by rw [Weights.scale]; exact mul_le_mul_of_nonneg_left e.mean hz
    refine (mul_le_mul_of_nonneg_left hm hp.le).trans ?_
    rw [← Real.rpow_add h.pos, ← Real.rpow_add h.pos]
    exact Real.rpow_le_rpow_of_exponent_le h.base
      (by linarith [row.large hj hs r hr hr', h.t, h.loss])

end Exceptional

namespace Recurrence

variable (R : Recurrence m W s τ η) (T : Terminal m W s τ η) (h : Scale W s τ η)
include R T h

/-- A dyad of the second term of (30) costs one factor of t.
The induction hypothesis is used only for the main part of N. -/
theorem dyad (row : Row s j x d) (hq : Order q) (hq' : q ≤ 8)
    (hr : x ≤ r) (hr' : r ∈ R.scales j) (hg : 3*τ + 3*η ≤ g)
    (lower : m.total j q ≤ W ^ (power s q - d + g)) :
    W ^ (r - branch s j) * (m.grid j).avg (fun i => R.N j r i * m.Z j q i) ≤
      W ^ (power s (q+2) - (d + (branch s j - x)) + g + τ + η + η) := by
  have hj := row.index
  have hj₁ : 1 ≤ j := by omega
  have hj₃ : j ≤ 3 := by omega
  have ht := R.top j hj₁ hj₃ r hr'
  obtain ⟨E, he, hn⟩ := R.rectangle j hj₁ hj₃ r hr'
  have hp := Real.rpow_nonneg h.pos.le (r - branch s j)
  have hm := (m.grid j).mono (fun i => mul_le_mul_of_nonneg_right (hn i) (m.nonneg j q i))
  simp only [add_mul, Weights.add, Weights.scale] at hm
  refine (mul_le_mul_of_nonneg_left hm hp).trans ?_
  rw [mul_add]
  refine h.add ?_ (he.weighted h T row hq hq' hr ht hg)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left lower
    (Real.rpow_nonneg h.pos.le (η + τ + main s j r))) hp).trans ?_
  rw [← Real.rpow_add h.pos, ← Real.rpow_add h.pos, power_succ]
  exact Real.rpow_le_rpow_of_exponent_le h.base (by linarith [row.ordinary r hr ht])

end Recurrence
end GaussCircle.Envelope
