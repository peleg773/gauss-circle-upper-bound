module

public import GaussCircle.Dual.Coefficients

/-! The two-interval sieve applied to the dual sums in §7.2. All
prefixes use the same set of sites and the three arithmetic pair tests. -/
@[expose] public noncomputable section
namespace GaussCircle.Dual
open Finset CommonPrime Real

def pairs (J : ℕ) (T ω : ℝ) (Ω : Finset (ℕ × ℕ)) :=
  Sieve.pairCount (fun s t : Ω => closePair J (coeffs T ω s) (coeffs T ω t))

theorem discrete_mono {J D Δ A B L : ℝ} (_hj : 0 ≤ J) (hd : 0 ≤ D)
    (hδ : 0 ≤ Δ) (ha : 0 ≤ A) (hab : A ≤ B) :
    Sieve.discreteTerms J D Δ A L ≤ Sieve.discreteTerms J D Δ B L := by
  unfold Sieve.discreteTerms
  gcongr

def cost (J : ℕ) (D D' ε C B L : ℝ) :=
  C * (J : ℝ)^ε * J * L * Sieve.discreteTerms J D (1+(J:ℝ)^6*D') B L

/-- The coefficient vector can have repetitions. The subtype counts each
site once even when two different sites give the same centered point. -/
theorem sixth_prefix {c K : ℝ} (hc : 0 < c) (hK : 1 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ {J : ℕ} {D D' ε T ω B : ℝ} {Ω : Finset (ℕ × ℕ)},
      0 < J → 0 ≤ ε → 0 ≤ D' →
      c * (J : ℝ)^(-(12/5 : ℝ)) * (1+(J : ℝ)^6*D')^(4/15 : ℝ) ≤ D →
      Sieve.LevelEstimate J D (1+(J : ℝ)^6*D') (K * (J : ℝ)^ε) →
      (∀ s ∈ Ω, |coeffs T ω s 4| ≤ D ∧ |coeffs T ω s 5| ≤ D') →
      (pairs J T ω Ω : ℝ) ≤ B →
      PrefixBound .six T ω Ω J (cost J D D' ε C B Ω.card) := by
  obtain ⟨C,hC,applySieve⟩ := Sieve.lemma6_uniform.{0} hc hK
  refine ⟨C,hC,?_⟩
  intro J D D' ε T ω B Ω hJ hε hd' hd hl hbox hp j hj d hd₁
  let x : Ω → Sieve.Point := fun s => coeffs T ω s.val
  have loc (s : Ω) : Sieve.Located D D' (center (x s)) :=
    centered_located (hbox _ s.property).1 (hbox _ s.property).2
  have est := applySieve hJ hε hd' hd hl (fun s => center (x s)) loc
    (a := fun s => d s.val) (fun s => hd₁ _ s.property) (prefix_norm J j)
  have hD : 0 < D := lt_of_lt_of_le (by positivity) hd
  have hδ : 0 < 1 + (J:ℝ)^6 * D' := by positivity
  have count : (Sieve.spacingPairs J (fun s => center (x s)) : ℝ) ≤ B :=
    (Nat.cast_le.mpr (count_projection J x)).trans hp
  have eq :
      (∑ s : Ω, d s.val * Sieve.weyl J (prefixWeight J j) (center (x s))) =
      ∑ s ∈ Ω, d s * ∑ r ∈ Icc 1 j, osc (poly .six T ω s r) := by
    simp only [x, weyl_prefix T ω _ (mem_Icc.mp hj).2]
    exact sum_attach Ω (fun s => d s * ∑ r ∈ Icc 1 j, osc (poly .six T ω s r))
  dsimp only at est
  rw [eq, Fintype.card_coe] at est
  exact est.trans (mul_le_mul_of_nonneg_left
    (discrete_mono (Nat.cast_nonneg J) hD.le hδ.le (Nat.cast_nonneg _) count) (by positivity))

/-- A simultaneous bound on the clipped dual rows entering §7.2.
The remaining analytic inputs here are (36) and the upper bound B on
the ordered-pair count for the last three Taylor coordinates. -/
theorem sixth_rows {c K : ℝ} (hc : 0 < c) (hK : 1 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ {J H : ℕ} {Q : Finset ℕ} {D D' ε T ω B R : ℝ},
      0 ≤ T → 0 < J → 0 ≤ ε → 0 ≤ D' → 0 < R →
      (∀ q ∈ Q, 0 < (q:ℝ)) →
      (∀ s ∈ sites H Q, amplitude T s * ((J:ℝ)/s.2)^7 ≤ 2*R) →
      c * (J : ℝ)^(-(12/5 : ℝ)) * (1+(J : ℝ)^6*D')^(4/15 : ℝ) ≤ D →
      Sieve.LevelEstimate J D (1+(J : ℝ)^6*D') (K * (J : ℝ)^ε) →
      (∀ s ∈ sites H Q, |coeffs T ω s 4| ≤ D ∧ |coeffs T ω s 5| ≤ D') →
      (pairs J T ω (sites H Q) : ℝ) ≤ B →
      ∀ (l u : ℕ → ℕ) (a : ℕ → ℂ), (∀ h, ‖a h‖ ≤ 1) →
        (∀ h ∈ Ico H (2*H), Ico (l h) (u h) ⊆ Q) →
        ‖∑ h ∈ Ico H (2*H), a h * ∑ q ∈ Ico (l h) (u h), row T ω h q‖ ≤
          2*(H:ℝ)*J + (1+2*π*R)*cost J D D' ε C B (sites H Q).card/J := by
  obtain ⟨C,hC,est⟩ := sixth_prefix hc hK
  refine ⟨C,hC,?_⟩
  intro J H Q D D' ε T ω B R hT hJ hε hd' hR hQ scale hd hl hbox hp l u a ha incl
  have hD : 0 < D := lt_of_lt_of_le (by positivity) hd
  have hB := le_trans (Nat.cast_nonneg _) hp
  exact rows_of_prefix hT hJ hR (by unfold cost Sieve.discreteTerms; positivity)
    hQ scale (est hJ hε hd' hd hl hbox hp) l u a ha incl

end GaussCircle.Dual
