module

public import GaussCircle.EnvelopeTiles
public import GaussCircle.DescentRays

/-! Summing the two tile estimates and recovering the recurrence
from (27), (9), local second moments and the rectangle estimates.
Every loss from summing scales is explicit. -/
@[expose] public noncomputable section
open MeasureTheory
namespace GaussCircle.Envelope

variable {α ι κ : Type*} [MeasurableSpace α] [Fintype ι] [Fintype κ]
variable {m : Moments ι} {W s τ η : ℝ}

/-- Split a finite collection of dyads at K = W ^ x.
On the small scales the common upper bound is K times the full
moment, and on the large scales k stays inside the sum. -/
theorem combine (h : Scale W s τ η) {S : Finset ℝ} {F G : ℝ → ℝ} {Z x b : ℝ}
    (hc : (S.card : ℝ) ≤ W ^ (η/4)) (hz : 0 ≤ Z) (hg : ∀ r ∈ S, 0 ≤ G r)
    (small : ∀ r ∈ S, F r ≤ W ^ (r + η/2) * Z)
    (large : ∀ r ∈ S, F r ≤ W ^ (r + η/2) * G r) :
    W ^ (η/4) * (∑ r ∈ S, W ^ (-b) * F r) ≤
      W ^ η * (W ^ (x-b) * Z + ∑ r ∈ S.filter (x ≤ ·), W ^ (r-b) * G r) := by
  have hb := Real.rpow_nonneg h.pos.le (-b)
  have hs : (∑ r ∈ S.filter (fun r => ¬ x ≤ r), W ^ (-b) * F r) ≤
      W ^ (3*η/4) * (W ^ (x-b) * Z) := by
    refine (Finset.sum_le_card_nsmul _ _ (W ^ (x-b+η/2) * Z) ?_).trans ?_
    · intro r hr
      obtain ⟨hr',hr''⟩ := Finset.mem_filter.mp hr
      refine (mul_le_mul_of_nonneg_left (small r hr') hb).trans ?_
      rw [← mul_assoc, ← Real.rpow_add h.pos]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le h.base (by linarith)) hz
    · rw [nsmul_eq_mul]
      have hc' : ((S.filter (fun r => ¬ x ≤ r)).card : ℝ) ≤ W ^ (η/4) :=
        le_trans (by exact_mod_cast Finset.card_filter_le S (fun r => ¬ x ≤ r)) hc
      refine (mul_le_mul_of_nonneg_right hc' (mul_nonneg (Real.rpow_nonneg h.pos.le _) hz)).trans_eq ?_
      rw [← mul_assoc, ← mul_assoc, ← Real.rpow_add h.pos, ← Real.rpow_add h.pos]
      congr 2
      ring
  have hl : (∑ r ∈ S.filter (x ≤ ·), W ^ (-b) * F r) ≤
      W ^ (3*η/4) * (∑ r ∈ S.filter (x ≤ ·), W ^ (r-b) * G r) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro r hr
    have hr' := (Finset.mem_filter.mp hr).1
    refine (mul_le_mul_of_nonneg_left (large r hr') hb).trans ?_
    rw [← mul_assoc, ← mul_assoc, ← Real.rpow_add h.pos, ← Real.rpow_add h.pos]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le h.base (by linarith [h.loss])) (hg r hr')
  rw [← Finset.sum_filter_add_sum_filter_not S (x ≤ ·), add_comm]
  refine (mul_le_mul_of_nonneg_left (add_le_add hs hl) (Real.rpow_nonneg h.pos.le (η/4))).trans_eq ?_
  rw [← mul_add, ← mul_assoc, ← Real.rpow_add h.pos, show η/4 + 3*η/4 = η by ring]

/-- Positive envelope input. The right side of 'broad' is the
localized (27) with the mode expansion (8). The Bⱼ⁻¹ comes from
normalizing both sides. No cutoff or two-order recurrence is assumed.
Finite truncation of the tiles and rounding losses must be covered
by the indicated powers. -/
structure Spatial (α κ : Type*) [MeasurableSpace α] [Fintype κ]
    (m : Moments ι) (W s τ η : ℝ) where
  scales : ℕ → Finset ℝ
  N : ℕ → ℝ → ι → ℝ
  tile : ℕ → ℕ → ℝ → Tiles α ι κ
  size : ∀ j, 1 ≤ j → j ≤ 3 → ((scales j).card : ℝ) ≤ W ^ (η/4)
  top : ∀ j, 1 ≤ j → j ≤ 3 → ∀ r ∈ scales j, r ≤ branch s j
  positive : ∀ j, 1 ≤ j → j ≤ 3 → ∀ r ∈ scales j, ∀ i, 0 ≤ N j r i
  rectangle : ∀ j, 1 ≤ j → j ≤ 3 → ∀ r ∈ scales j,
    ∃ E, Exceptional m W s τ η j r E ∧ ∀ i, N j r i ≤ W ^ (η + τ + main s j r) + E i
  localized : ∀ j, 1 ≤ j → j ≤ 3 → ∀ p : ℕ, 3 ≤ p → p ≤ 5 → ∀ r ∈ scales j,
    Localized (tile j p r) m j (N j r) W η r
  broad : ∀ j, 1 ≤ j → j ≤ 3 → ∀ p : ℕ, 3 ≤ p → p ≤ 5 →
    m.total (j-1) (p*2) ≤ W ^ (η/4) *
      ∑ r ∈ scales j, W ^ (-branch s j) * (tile j p r).energy p

namespace Spatial

variable (P : Spatial α κ m W s τ η) (h : Scale W s τ η)

/-- Equation (30) constructed from the spatial inputs. -/
def recurrence (P : Spatial α κ m W s τ η) (h : Scale W s τ η) :
    Recurrence m W s τ η where
  scales := P.scales
  N := P.N
  size := fun j h₁ h₃ => (P.size j h₁ h₃).trans
    (Real.rpow_le_rpow_of_exponent_le h.base (by linarith [h.loss]))
  top := P.top
  rectangle := P.rectangle
  envelope := by
    intro j h₁ h₃ q hq hq' x _ _
    obtain ⟨p,hp⟩ := hq.2.2
    have he : q = p*2 := by omega
    have h₄ := hq.1
    have hp₃ : 3 ≤ p+1 := by omega
    have hp₅ : p+1 ≤ 5 := by omega
    have hn : Order ((p+1)*2) := by
      exact ⟨by omega, by omega, p+1, by omega⟩
    have hq₂ : Order (p*2) := he ▸ hq
    rw [he, show p*2 + 2 = (p+1)*2 by omega]
    refine (P.broad j h₁ h₃ _ hp₃ hp₅).trans ?_
    have hG (r : ℝ) (hr : r ∈ P.scales j) :=
      (m.grid j).pos (fun i => mul_nonneg (P.positive j h₁ h₃ r hr i) (m.nonneg j (p*2) i))
    refine combine h (P.size j h₁ h₃) ((m.grid j).pos (m.nonneg j ((p+1)*2))) hG ?_ ?_
    · intro r hr
      exact (P.localized j h₁ h₃ _ hp₃ hp₅ r hr).small h.pos hn
    · intro r hr
      exact (P.localized j h₁ h₃ _ hp₃ hp₅ r hr).large h.pos hq₂ (P.positive j h₁ h₃ r hr)

include P h

/-- The retained moment without taking (30) as input. -/
theorem tenth (T : Terminal m W s τ η) :
    m.total 0 10 ≤ W ^ (momentLoss s + 6*τ + 18*η) :=
  (P.recurrence h).tenth T h

/-- Full normalized estimate (5), conditional on the localized
analytic inputs, the terminal inputs and discarded-ray decoupling.
The cap averages can use a larger window ν than the whole patch μ. -/
theorem proposition_two {β : Type*} [MeasurableSpace β] {μ : Measure β}
    [IsProbabilityMeasure μ] {ν : Measure β} (C : Caps ν m W s τ η) (D : Rays μ W τ η) {t : ℝ} (ht : t = W ^ τ)
    {F : β → ℂ}
    (square : (moment μ F 10) ^ (1/10 : ℝ) ≤ W ^ η *
      (W * (m.total 0 10) ^ (1/10 : ℝ) + ∑ r ∈ D.groups, D.group r)) :
    (moment μ F 10) ^ (1/10 : ℝ) / W ≤ t * W ^ (momentLoss s/10 + 7*η) :=
  D.full_patch h (P.recurrence h) (C.terminal h) ht square

end Spatial
end GaussCircle.Envelope
