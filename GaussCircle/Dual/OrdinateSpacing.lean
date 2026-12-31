module

public import GaussCircle.Dual.OrdinateSpacingSargos

/-! The second spacing estimate in [C, (4.16)]. The only analytic input
is `RobertSargos`, for the power −1/8. The two groups use exactly the
cut at 11V/8 and the scales 3V/4 and 5V/4 of [C, p. 15]. -/

@[expose] public noncomputable section
namespace GaussCircle.Dual.Pair
open Finset

/-- The second ordered pair count of [C, p. 15] at tolerance D/Y. -/
def By (r V D Y : ℝ) (I : Finset (ℕ × ℕ)) : ℕ :=
  ((I ×ˢ I).filter fun w =>
    |legendreY r V w.1.1 w.1.2 - legendreY r V w.2.1 w.2.2| ≤ D/Y).card

variable {ε K lo hi D : ℝ}

/-- The gap estimate is uniform even when the set of integer shifts
is empty. Otherwise 1 ≤ t ≤ V/8 guarantees both dyadic scales exceed 2. -/
theorem ordinateGap_le (rs : RobertSargos) (ep : 0 < ε) (Kp : 0 < K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (V : ℝ) (I : Finset (ℕ × ℕ)), 0 < V →
      (∀ p ∈ I, V ≤ (p.1:ℝ) ∧ (p.1:ℝ) < 2*V ∧ 0 < (p.2:ℝ) ∧ (p.2:ℝ) ≤ V/8) →
      ((closeOrdinatePairs I ordinateGap (K/V^2 * V^(-(1/8):ℝ))).card : ℝ) ≤ C*V^ε*V^2 := by
  obtain ⟨B, Bp, bound⟩ := rs ε ep
  refine ⟨8 * (B * 2^ε * (4+128*K)), by positivity, ?_⟩
  intro V I Vp box
  by_cases h : I.Nonempty
  · obtain ⟨p, hp⟩ := h
    obtain ⟨_, _, tp, tu⟩ := box p hp
    have one : (1:ℝ) ≤ p.2 := by
      exact_mod_cast (show 1 ≤ p.2 from Nat.cast_pos.mp tp)
    have large : 8 ≤ V := by linarith only [one, tu]
    let P (q : ℕ × ℕ) := (q.1:ℝ) ≤ 11*V/8
    have left : ∀ q ∈ I.filter P, 3*V/4 < (q.1:ℝ) ∧ (q.1:ℝ) + q.2 ≤ 2*(3*V/4) := by
      intro q hq
      obtain ⟨mem, small⟩ := mem_filter.mp hq
      obtain ⟨l, _, _, u⟩ := box q mem
      unfold P at small
      constructor <;> linarith only [l, Vp, u, small]
    have right : ∀ q ∈ I.filter (fun q => ¬P q),
        5*V/4 < (q.1:ℝ) ∧ (q.1:ℝ) + q.2 ≤ 2*(5*V/4) := by
      intro q hq
      obtain ⟨mem, big⟩ := mem_filter.mp hq
      obtain ⟨_, v, _, u⟩ := box q mem
      unfold P at big
      constructor <;> linarith only [v, Vp, u, big]
    have a := ordinateGap_group Vp Kp (by linarith only [large] : 2 ≤ 3*V/4)
      (by linarith only [Vp]) ep Bp bound left
    have b := ordinateGap_group Vp Kp (by linarith only [large] : 2 ≤ 5*V/4)
      (by linarith only [Vp]) ep Bp bound right
    refine (Nat.cast_le.mpr (two_group_spacing I ordinateGap (K/V^2 * V^(-(1/8):ℝ)) P)).trans ?_
    rw [Nat.cast_mul, Nat.cast_add]
    exact (mul_le_mul_of_nonneg_left (add_le_add a b) (Nat.cast_nonneg _)).trans_eq
      (by norm_num; ring)
  · rw [not_nonempty_iff_eq_empty.mp h]
    simp only [closeOrdinatePairs, empty_product, filter_empty, card_empty, Nat.cast_zero]
    positivity

/-- [C, (4.16)] with any fixed positive numerator D in the tolerance
D/(H r V). The constant is uniform in the lower cutoff lo. -/
theorem By_eps (rs : RobertSargos) (ep : 0 < ε) (hip : 0 < hi) (Dp : 0 < D) :
    ∃ C : ℝ, 0 < C ∧ ∀ (lo : ℝ) (V : ℕ) (H r : ℝ) (I : Finset (ℕ × ℕ)),
      0 < lo → 1 ≤ V → (V:ℝ) ≤ H → 0 < r → 8*hi*r ≤ 1 →
      (∀ p ∈ I, V ≤ p.1 ∧ p.1 < 2*V ∧ lo*r*V ≤ (p.2:ℝ) ∧ (p.2:ℝ) ≤ hi*r*V) →
      (By r V D (H*r*V) I : ℝ) ≤ C*(V:ℝ)^ε*(V:ℝ)^2 := by
  obtain ⟨C, Cp, bound⟩ := ordinateGap_le rs ep (by positivity : 0 < hi^9 * D)
  refine ⟨C, Cp, ?_⟩
  intro lo V H r I lop one VH rp small box
  have Vp : 0 < (V:ℝ) := Nat.cast_pos.mpr one
  have region (p) (hp : p ∈ I) :
      (V:ℝ) ≤ p.1 ∧ 0 < (p.2:ℝ) ∧ (p.2:ℝ) ≤ hi*r*V := by
    obtain ⟨v, _, l, u⟩ := box p hp
    exact ⟨Nat.cast_le.mpr v, lt_of_lt_of_le (by positivity) l, u⟩
  have short (p) (hp : p ∈ I) :
      (V:ℝ) ≤ p.1 ∧ (p.1:ℝ) < 2*V ∧ 0 < (p.2:ℝ) ∧ (p.2:ℝ) ≤ (V:ℝ)/8 := by
    obtain ⟨l, pos, u⟩ := region p hp
    refine ⟨l, by exact_mod_cast (box p hp).2.1, pos, u.trans ?_⟩
    linarith only [mul_le_mul_of_nonneg_right small Vp.le]
  refine le_trans ?_ (bound V I Vp short)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro w hw
  obtain ⟨mem, near⟩ := mem_filter.mp hw
  exact mem_filter.mpr ⟨mem, ordinateGap_near rp Vp VH hip Dp
    (region _ (mem_product.mp mem).1) (region _ (mem_product.mp mem).2) near⟩

/-- Unit-tolerance version, directly in terms of the Legendre ordinates. -/
theorem By_le (rs : RobertSargos) (ep : 0 < ε) (lop : 0 < lo) (hip : 0 < hi) :
    ∃ C : ℝ, 0 < C ∧ ∀ (V : ℕ) (H r : ℝ) (I : Finset (ℕ × ℕ)),
      1 ≤ V → (V:ℝ) ≤ H → 0 < r → 8*hi*r ≤ 1 →
      (∀ p ∈ I, V ≤ p.1 ∧ p.1 < 2*V ∧ lo*r*V ≤ (p.2:ℝ) ∧ (p.2:ℝ) ≤ hi*r*V) →
      (((I ×ˢ I).filter fun w =>
        |legendreY r V w.1.1 w.1.2 - legendreY r V w.2.1 w.2.2| ≤ 1/(H*r*V)).card : ℝ) ≤
        C*(V:ℝ)^ε*(V:ℝ)^2 := by
  obtain ⟨C, Cp, bound⟩ := By_eps rs ep hip zero_lt_one
  exact ⟨C, Cp, fun V H r I => bound lo V H r I lop⟩

end GaussCircle.Dual.Pair
