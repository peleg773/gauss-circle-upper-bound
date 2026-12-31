module

public import GaussCircle.Dual.OrdinateSpacingGap
public import GaussCircle.Dual.OrdinateSpacingGroups

/-! Apply Robert–Sargos to each of the two dyadic groups of [C, p. 15].
The analytic estimate on four independent integers is an explicit hypothesis. -/

@[expose] public noncomputable section
namespace GaussCircle.Dual.Pair
open Finset Real

/-- Four independent integers in (A,2A], with relative tolerance δ. -/
def reciprocalEighthQuads (A δ : ℝ) : Finset OrderedPair :=
  let J := Ioc ⌊A⌋₊ ⌊2*A⌋₊
  ((J ×ˢ J) ×ˢ (J ×ˢ J)).filter fun w =>
    |(w.1.1:ℝ)^(-(1/8):ℝ) + (w.1.2:ℝ)^(-(1/8):ℝ) -
      ((w.2.1:ℝ)^(-(1/8):ℝ) + (w.2.2:ℝ)^(-(1/8):ℝ))| < δ*A^(-(1/8):ℝ)

/-- Robert and Sargos, *Three-dimensional exponential sums with monomials*,
§5, Theorem 2 ([C, ref. 48]), restricted to exponent −1/8. -/
def RobertSargos : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ A δ : ℝ, 2 ≤ A → 0 < δ →
    ((reciprocalEighthQuads A δ).card : ℝ) ≤ C * A^ε * (A^2 + δ*A^4)

variable {A V K ε C : ℝ} {I : Finset (ℕ × ℕ)}

private theorem eighth_scale (Vp : 0 < V) (Ap : 0 < A) (au : A ≤ 2*V) :
    V^(-(1/8):ℝ) ≤ 2*A^(-(1/8):ℝ) := by
  have small := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
    (by norm_num : (-1:ℝ) ≤ -(1/8))
  rw [Real.rpow_neg_one] at small
  have large := Real.rpow_le_rpow_of_nonpos Ap au (by norm_num : -(1/8:ℝ) ≤ 0)
  rw [Real.mul_rpow (by norm_num) Vp.le] at large
  linarith only [large, mul_le_mul_of_nonneg_right small
    (by positivity : 0 ≤ V^(-(1/8):ℝ))]

/-- On a single group the transformation of [C, p. 15] recovers both
shifts by subtraction. The slack in 8K allows strict tolerance. -/
theorem ordinateGap_injection (Vp : 0 < V) (Kp : 0 < K) (Ap : 0 < A) (au : A ≤ 2*V)
    (box : ∀ p ∈ I, A < (p.1:ℝ) ∧ (p.1:ℝ) + p.2 ≤ 2*A) :
    (closeOrdinatePairs I ordinateGap (2*(K/V^2 * V^(-(1/8):ℝ)))).card ≤
      (reciprocalEighthQuads A (8*K/V^2)).card := by
  have ends (p) (hp : p ∈ I) :
      p.1 ∈ Ioc ⌊A⌋₊ ⌊2*A⌋₊ ∧ p.1+p.2 ∈ Ioc ⌊A⌋₊ ⌊2*A⌋₊ := by
    obtain ⟨l,u⟩ := box p hp
    have lo := (Nat.floor_lt Ap.le).mpr l
    have hi : p.1+p.2 ≤ ⌊2*A⌋₊ := Nat.le_floor (by rwa [Nat.cast_add])
    exact ⟨mem_Ioc.mpr ⟨lo, by omega⟩, mem_Ioc.mpr ⟨by omega, hi⟩⟩
  let F (w : OrderedPair) := ((w.1.1,w.2.1+w.2.2),(w.1.1+w.1.2,w.2.1))
  apply card_le_card_of_injOn F
  · intro w hw
    obtain ⟨mem, near⟩ := mem_filter.mp hw
    obtain ⟨a,c⟩ := ends w.1 (mem_product.mp mem).1
    obtain ⟨d,b⟩ := ends w.2 (mem_product.mp mem).2
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨a,b⟩, mem_product.mpr ⟨c,d⟩⟩, ?_⟩
    have strict : 2*(K/V^2 * V^(-(1/8):ℝ)) < 8*K/V^2 * A^(-(1/8):ℝ) := by
      calc
        _ ≤ 2*(K/V^2 * (2*A^(-(1/8):ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (eighth_scale Vp Ap au) (by positivity)) (by norm_num)
        _ = 4*K/V^2 * A^(-(1/8):ℝ) := by ring
        _ < _ := by gcongr; norm_num
    simp only [F, Nat.cast_add]
    refine lt_of_eq_of_lt ?_ (near.trans_lt strict)
    unfold ordinateGap
    congr 1
    ring
  · intro w _ w' _ he
    simp only [F, Prod.mk.injEq] at he
    exact Prod.ext (Prod.ext he.1.1 (by omega)) (Prod.ext he.2.2 (by omega))

private theorem sargos_cost (Vp : 0 < V) (Kp : 0 < K) (Ap : 0 < A) (au : A ≤ 2*V)
    (ep : 0 < ε) (Cp : 0 < C) :
    C * A^ε * (A^2 + 8*K/V^2*A^4) ≤
      C * 2^ε * (4+128*K) * V^ε * V^2 := by
  calc
    _ ≤ C * (2*V)^ε * ((2*V)^2 + 8*K/V^2*(2*V)^4) := by gcongr
    _ = _ := by
      rw [Real.mul_rpow (by norm_num) Vp.le]
      field_simp
      ring

/-- Uniform estimate on either of the two groups, for any positive
constant K in the tolerance K V⁻² V^(-1/8). -/
theorem ordinateGap_group (Vp : 0 < V) (Kp : 0 < K) (al : 2 ≤ A) (au : A ≤ 2*V)
    (ep : 0 < ε) (Cp : 0 < C)
    (rs : ∀ a δ : ℝ, 2 ≤ a → 0 < δ →
      ((reciprocalEighthQuads a δ).card : ℝ) ≤ C * a^ε * (a^2 + δ*a^4))
    (box : ∀ p ∈ I, A < (p.1:ℝ) ∧ (p.1:ℝ) + p.2 ≤ 2*A) :
    ((closeOrdinatePairs I ordinateGap (2*(K/V^2 * V^(-(1/8):ℝ)))).card : ℝ) ≤
      C * 2^ε * (4+128*K) * V^ε * V^2 := by
  have Ap : 0 < A := by linarith only [al]
  exact (Nat.cast_le.mpr (ordinateGap_injection Vp Kp Ap au box)).trans
    ((rs A _ al (by positivity)).trans (sargos_cost Vp Kp Ap au ep Cp))

end GaussCircle.Dual.Pair
