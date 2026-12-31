module

public import GaussCircle.Dual.Transform

/-! Section 7.2 below the two-interval range. The external input is
Wang, Lemma 2.2 at d = 5. The coefficient sites can have multiplicities.
We apply the lemma to every prefix of the shifted polynomial sum. -/
set_option maxHeartbeats 1000000
@[expose] public noncomputable section
namespace GaussCircle.Dual.Wang
open Finset CommonPrime

def terms (D Δ B L : ℝ) :=
  (Δ*D*(B/L^2))^(1/30:ℝ) + (Δ*(B/L^2))^(1/20:ℝ)

/-- The conclusion of [Wa, Lemma 2.2] specialized to dimension five.
Here the first four coordinates have been centered. -/
def Discrete (C η : ℝ) : Prop :=
  ∀ {J : ℕ} {D D' : ℝ}, 0 < J → ((J:ℝ)^4)⁻¹ ≤ D → D ≤ 1/4 → 0 ≤ D' →
    ∀ {ι : Type} [Fintype ι] (x : ι → Sieve.Point), (∀ j, Sieve.Located D D' (x j)) →
      ∀ {a : ι → ℂ}, (∀ j, ‖a j‖ ≤ 1) → ∀ {b : Fin J → ℂ}, (∀ k, ‖b k‖ ≤ 1) →
        let L : ℝ := Fintype.card ι
        let B : ℝ := Sieve.spacingPairs J x
        let Δ := 1 + (J : ℝ)^6 * D'
        ‖∑ j, a j * Sieve.weyl J b (x j)‖ ≤ C * (J : ℝ)^η * J*L * terms D Δ B L

def Lemma22 : Prop := ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 < C ∧ Discrete C η

theorem prefix_bound {C η : ℝ} (hc : 0 < C) (est : Discrete C η)
    {T ω D D' B : ℝ} {J : ℕ} {Ω : Finset (ℕ × ℕ)}
    (hj : 0 < J) (hl : ((J:ℝ)^4)⁻¹ ≤ D) (hu : D ≤ 1/4) (hd : 0 ≤ D')
    (box : ∀ s ∈ Ω, |coeffs T ω s 4| ≤ D ∧ |coeffs T ω s 5| ≤ D')
    (hp : (pairs J T ω Ω : ℝ) ≤ B) :
    PrefixBound .six T ω Ω J
      (C * (J : ℝ)^η * J * Ω.card * terms D (1+(J:ℝ)^6*D') B Ω.card) := by
  intro j hj' d hd'
  let x : Ω → Sieve.Point := fun s => coeffs T ω s.val
  have loc (s : Ω) : Sieve.Located D D' (center (x s)) :=
    centered_located (box _ s.property).1 (box _ s.property).2
  have h := est hj hl hu hd (fun s => center (x s)) loc
    (a := fun s => d s.val) (fun s => hd' _ s.property) (prefix_norm J j)
  have hn := le_trans (by positivity : (0:ℝ) ≤ ((J:ℝ)^4)⁻¹) hl
  have count : (Sieve.spacingPairs J (fun s => center (x s)) : ℝ) ≤ B :=
    (Nat.cast_le.mpr (count_projection J x)).trans hp
  have eq :
      (∑ s : Ω, d s.val * Sieve.weyl J (prefixWeight J j) (center (x s))) =
      ∑ s ∈ Ω, d s * ∑ r ∈ Icc 1 j, osc (poly .six T ω s r) := by
    simp only [x, weyl_prefix T ω _ (mem_Icc.mp hj').2]
    exact sum_attach Ω (fun s => d s * ∑ r ∈ Icc 1 j, osc (poly .six T ω s r))
  dsimp only at h
  rw [eq, Fintype.card_coe] at h
  apply h.trans
  unfold terms
  gcongr

theorem lower {T p m : ℝ} (ht : 1 ≤ T) (hp : 0.6255 ≤ p) (hu : p ≤ 9/14)
    (hm : m ≤ 1/2) (hh : 1/12 ≤ h p m) :
    ((sixthLength T p m:ℝ)^4)⁻¹ ≤ D T p m := by
  have ht' : 0 < T := by linarith
  rw [width_eq ht']
  calc
    _ ≤ ((T^(ξ p-m))^4)⁻¹ := by
      rw [← one_div,← one_div]
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity)
        (sixth_bounds ht hp hm).2.1 4)
    _ ≤ T^(d₅ p m) := by
      rw [← Real.rpow_mul_natCast ht'.le,← Real.rpow_neg ht'.le]
      apply Real.rpow_le_rpow_of_exponent_le ht
      push_cast
      unfold d₅ ξ
      unfold h at hh
      linarith
    _ ≤ _ := le_mul_of_one_le_left (by positivity) (by norm_num [fifthConstant])

/-- For bounded T the upper-width assumption in [Wa] may fail. The
second derivative test then suffices with a uniform constant. -/
theorem wide {T : ℝ} (b : Block T) (ht : 4 ≤ T) (hp : 0.6255 ≤ b.p)
    (hd : 1/4 ≤ D T b.p b.m) :
    b.S ≤ (800000 * (4*fifthConstant)^20) * T^θ := by
  have ht' : 0 < T := by linarith
  have hb : 1 ≤ T := by linarith
  obtain ⟨hm,hu,_⟩ := b.parameters ht
  have ha : T^(1/500:ℝ) ≤ 4*fifthConstant := by
    have hs : D T b.p b.m ≤ fifthConstant * T^(-(1/500:ℝ)) := by
      rw [width_eq ht']
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hb
        (by unfold d₅; linarith)) (by norm_num [fifthConstant])
    rw [Real.rpow_neg ht'.le,← div_eq_mul_inv] at hs
    linarith only [(le_div_iff₀ (by positivity)).mp (hd.trans hs)]
  apply (SmallH.block_second b ht).trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  calc
    _ ≤ (T^(1/500:ℝ))^20 * T^θ := by
      rw [← Real.rpow_mul_natCast ht'.le,← Real.rpow_add ht']
      apply Real.rpow_le_rpow_of_exponent_le hb
      push_cast
      unfold θ
      linarith
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ha _) (by positivity)

end GaussCircle.Dual.Wang
