module

public import GaussCircle.Dual.Wang

/-! Fold the fifth coordinate into a box of width one half. Each parity
of the half-period label gives a common twist of the prefix weights. -/
set_option maxHeartbeats 1000000
@[expose] public noncomputable section
namespace GaussCircle.Dual.Low
open CommonPrime Finset

def label (x : Sieve.Point) : ℕ := ⌊2*x 4⌋₊

def fold (x : Sieve.Point) : Sieve.Point :=
  fun i => if i = 4 then x 4 - (label x:ℝ)/2 - 1/4 else center x i

private theorem located {x : Sieve.Point} {D' : ℝ} (hx : 0 ≤ x 4) (hy : |x 5| ≤ D') :
    Sieve.Located (1/4) D' (fold x) := by
  intro i
  by_cases hi : i = 4
  · subst i
    norm_num [fold, label, abs_le]
    constructor
    · linarith [Nat.floor_le (by positivity : 0 ≤ 2*x 4)]
    · linarith [Nat.lt_floor_add_one (2*x 4)]
  rw [fold, ite_eq_right hi]
  have h := centered_located (le_refl |x 4|) hy i
  simpa only [ite_eq_right (show i.val ≠ 4 by omega)] using h

private def twist (J j p : ℕ) (k : Fin J) : ℂ :=
  prefixWeight J j k * osc ((1/4+(p:ℝ)/2)*((k.val+1:ℕ):ℝ)^5)

private theorem weyl_fold (J j : ℕ) (x : Sieve.Point) :
    Sieve.weyl J (twist J j (label x % 2)) (fold x) =
      Sieve.weyl J (prefixWeight J j) (center x) := by
  have hf (i : Fin 6) :
      fold x i = center x i - (if i = 4 then (label x:ℝ)/2 + 1/4 else 0) := by
    by_cases hi : i = 4
    · subst i
      simp [fold, center, winding, sub_add_eq_sub_sub]
    · simp [fold, hi]
  have phase (n : ℕ) : Sieve.phase n (fold x) =
      Sieve.phase n (center x) - ((label x:ℝ)/2 + 1/4)*(n:ℝ)^5 := by
    simp [Sieve.phase, hf, sub_mul, sum_sub_distrib, ite_mul]
  have div : ((label x % 2:ℕ):ℝ) + 2*((label x / 2:ℕ):ℝ) = label x := by
    exact_mod_cast Nat.mod_add_div (label x) 2
  apply sum_congr rfl
  intro k _
  let n := k.val+1
  have shift : (1/4+((label x % 2:ℕ):ℝ)/2)*(n:ℝ)^5 + Sieve.phase n (fold x) =
      Sieve.phase n (center x) + (↑(-((label x / 2:ℕ):ℤ)*(n:ℤ)^5) : ℝ) := by
    rw [phase]
    simp only [Int.cast_mul, Int.cast_neg, Int.cast_pow, Int.cast_natCast]
    linear_combination ((n:ℝ)^5/2) * div
  rw [twist, mul_assoc, Sieve.wave, Sieve.wave, ← osc_eq_e, ← osc_eq_e,
    ← osc_add, shift, osc_add, osc_int, mul_one]

theorem prefix_bound {C η : ℝ} (hc : 0 < C) (est : Wang.Discrete C η)
    {T ω D' B : ℝ} {J : ℕ} {Ω : Finset (ℕ × ℕ)}
    (hj : 0 < J) (hl : ((J:ℝ)^4)⁻¹ ≤ 1/4) (hd : 0 ≤ D')
    (box : ∀ s ∈ Ω, 0 ≤ coeffs T ω s 4 ∧ |coeffs T ω s 5| ≤ D')
    (hp : (Sieve.spacingPairs J (fun s : Ω => fold (coeffs T ω s.val)) : ℝ) ≤ B) :
    PrefixBound .six T ω Ω J
      (2*C * (J : ℝ)^η * J * Ω.card * Wang.terms (1/4) (1+(J:ℝ)^6*D') B Ω.card) := by
  intro j hj' d hd'
  let x : Ω → Sieve.Point := fun s => coeffs T ω s.val
  have loc (s : Ω) : Sieve.Located (1/4) D' (fold (x s)) :=
    located (box _ s.property).1 (box _ s.property).2
  let a (p : ℕ) (s : Ω) := if label (x s) % 2 = p then d s.val else 0
  let F (p : ℕ) := ∑ s : Ω, a p s * Sieve.weyl J (twist J j p) (fold (x s))
  have bound (p : ℕ) : ‖F p‖ ≤
      C * (J : ℝ)^η * J * Ω.card * Wang.terms (1/4) (1+(J:ℝ)^6*D') B Ω.card := by
    have ha (s : Ω) : ‖a p s‖ ≤ 1 := by
      unfold a
      split
      · exact hd' _ s.property
      · simp
    have hb (k : Fin J) : ‖twist J j p k‖ ≤ 1 := by
      rw [twist, norm_mul, osc_norm, mul_one]
      exact prefix_norm J j k
    have h := est hj hl le_rfl hd (fun s => fold (x s)) loc ha hb
    dsimp only at h
    rw [Fintype.card_coe] at h
    apply h.trans
    unfold Wang.terms
    gcongr
  have eq : F 0 + F 1 = ∑ s ∈ Ω, d s * ∑ r ∈ Icc 1 j, osc (poly .six T ω s r) := by
    unfold F
    rw [← sum_add_distrib, ← sum_attach Ω (fun s => d s * ∑ r ∈ Icc 1 j, osc (poly .six T ω s r))]
    apply sum_congr rfl
    intro s _
    rw [← weyl_prefix T ω s.val (mem_Icc.mp hj').2, ← weyl_fold]
    rcases (show label (x s) % 2 = 0 ∨ label (x s) % 2 = 1 by omega) with h | h <;>
      dsimp only [x] at h <;> simp [a, x, h]
  rw [← eq]
  exact (norm_add_le _ _).trans ((add_le_add (bound 0) (bound 1)).trans_eq (by ring))

end GaussCircle.Dual.Low
