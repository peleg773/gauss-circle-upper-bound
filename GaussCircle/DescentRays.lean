module

public import GaussCircle.DescentIteration
public import GaussCircle.EnvelopePairs
public import Mathlib.Data.Finset.Max

/-! Restoration of the discarded rays in §2.2. The base-W exponent
of the size g of a ray is r. Grouping, the site and orthogonality
estimates and the square-sum decoupling are analytic inputs. -/
@[expose] public noncomputable section
open MeasureTheory
namespace GaussCircle.Envelope

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {W s τ η r : ℝ}

/-- The real abscissae in a finite separated set occupy at least
(card - 1) gaps, including when card is zero. -/
theorem packing (S : Finset ℝ) {a b δ : ℝ} (hab : a ≤ b + δ)
    (band : ∀ x ∈ S, a ≤ x ∧ x ≤ b)
    (gap : ∀ x ∈ S, ∀ y ∈ S, x < y → δ ≤ y - x) :
    (S.card : ℝ) * δ ≤ b - a + δ := by
  induction S using Finset.induction_on_max generalizing b with
  | empty => simp only [Finset.card_empty, Nat.cast_zero, zero_mul]; linarith
  | insert x S hmax ih =>
    have hn : x ∉ S := fun hx => (lt_irrefl x) (hmax x hx)
    have hx := band x (Finset.mem_insert_self x S)
    have hi : (S.card : ℝ) * δ ≤ x - δ - a + δ := by
      apply ih (by linarith)
      · intro y hy
        have hy' : y ∈ insert x S := Finset.mem_insert_of_mem hy
        have hd := gap y hy' x (Finset.mem_insert_self x S) (hmax y hy)
        exact ⟨(band y hy').1, by linarith⟩
      · intro y hy z hz
        exact gap y (Finset.mem_insert_of_mem hy) z (Finset.mem_insert_of_mem hz)
    rw [Finset.card_insert_of_notMem hn, Nat.cast_add, Nat.cast_one]
    linarith

/-- Normalized slope of a ray of denominator at most L/g, allowing
the constant in L ≍ Wt to be as large as W ^ η. -/
def Ray (W τ η r offset x : ℝ) : Prop :=
  ∃ p d : ℤ, 0 < (d:ℝ) ∧ (d:ℝ) ≤ W ^ (1 + τ + η - r) ∧
    x = W ^ (2*τ) * ((p:ℝ)/d - offset)

/-- Separation by a nonzero integer determinant. -/
theorem separation {u x y : ℝ} (hW : 0 < W)
    (hx : Ray W τ η r u x) (hy : Ray W τ η r u y) (hxy : x < y) :
    W ^ (2*r - 2 - 2*η) ≤ y - x := by
  obtain ⟨p,d,hd,hd',rfl⟩ := hx
  obtain ⟨q,e,he,he',rfl⟩ := hy
  have hw := Real.rpow_pos_of_pos hW (2*τ)
  have hlt := (mul_lt_mul_iff_right₀ hw).mp hxy
  have hde := (div_lt_div_iff₀ hd he).mp (show (p:ℝ)/d < (q:ℝ)/e by linarith)
  have hdet : (1:ℝ) ≤ (q:ℝ)*d - (p:ℝ)*e := by
    have hi : p*e < q*d := by exact_mod_cast hde
    exact_mod_cast (show 1 ≤ q*d - p*e by omega)
  have hh := mul_le_mul hd' he' he.le (hd.trans_le hd').le
  rw [← Real.rpow_add hW] at hh
  rw [← mul_sub, sub_sub_sub_cancel_right, div_sub_div _ _ he.ne' hd.ne', ← mul_div_assoc]
  apply (le_div_iff₀ (mul_pos he hd)).mpr
  calc
    _ ≤ W ^ (2*r - 2 - 2*η) * W ^ (1 + τ + η - r + (1 + τ + η - r)) := by
      rw [mul_comm (e:ℝ)]
      exact mul_le_mul_of_nonneg_left hh (Real.rpow_nonneg hW.le _)
    _ = W ^ (2*τ) := by rw [← Real.rpow_add hW]; congr 1; ring
    _ ≤ _ := by rw [mul_comm (e:ℝ) (p:ℝ)]; exact le_mul_of_one_le_right hw.le hdet

/-- The norms here are unnormalized in W, with μ the averaging
measure on the torus and the vertical patch. -/
structure Rays (μ : Measure α) (W τ η : ℝ) where
  groups : Finset ℝ
  slopes : ℝ → Finset ℝ
  F : ℝ → ℝ → α → ℂ
  offset : ℝ
  left : ℝ
  count : (groups.card : ℝ) ≤ W ^ η
  sizes : ∀ r ∈ groups, 0 ≤ r ∧ r ≤ 1 + τ + η
  band : ∀ r ∈ groups, ∀ x ∈ slopes r, left ≤ x ∧ x ≤ left + W ^ η
  rational : ∀ r ∈ groups, ∀ x ∈ slopes r, Ray W τ η r offset x
  sites : ∀ r x, Sites μ (F r x)
  cardinal : ∀ r ∈ groups, ∀ x ∈ slopes r, ((sites r x).points.card : ℝ) ≤ W ^ (r + η)
  orthogonality : ∀ r ∈ groups, ∀ x ∈ slopes r, (sites r x).supports {0}

namespace Rays

variable (P : Rays μ W τ η) (h : Scale W s τ η)

def group (r : ℝ) :=
  (∑ x ∈ P.slopes r, (moment μ (P.F r x) 10) ^ (1/5 : ℝ)) ^ (1/2 : ℝ)

include h

/-- The O(1 + W²/g²) bound for the number of rays. -/
theorem population (hr : r ∈ P.groups) :
    ((P.slopes r).card : ℝ) ≤ W ^ (max 0 (2 - 2*r) + 4*η) := by
  let δ := W ^ (2*r - 2 - 2*η)
  have hδ : 0 < δ := Real.rpow_pos_of_pos h.pos _
  have hw := Real.rpow_pos_of_pos h.pos η
  have hp := packing (P.slopes r) (δ := δ) (by linarith : P.left ≤ P.left + W ^ η + δ)
    (P.band r hr) (fun x hx y hy => separation h.pos (P.rational r hr x hx) (P.rational r hr y hy))
  have hc : ((P.slopes r).card : ℝ) ≤ W ^ η / δ + 1 := by
    apply (le_div_iff₀ hδ).mpr at hp
    rw [show P.left + W ^ η - P.left + δ = W ^ η + δ by ring, add_div, div_self hδ.ne'] at hp
    exact hp
  refine hc.trans ?_
  rw [show max 0 (2 - 2*r) + 4*η = (max 0 (2 - 2*r) + 3*η) + η by ring]
  apply h.add
  · dsimp [δ]
    rw [← Real.rpow_sub h.pos]
    exact Real.rpow_le_rpow_of_exponent_le h.base (by linarith [le_max_right (0:ℝ) (2-2*r)])
  · exact Real.one_le_rpow h.base (by linarith [h.loss, le_max_left (0:ℝ) (2-2*r)])

variable [IsProbabilityMeasure μ]

/-- The tenth moment on one ray follows by bounding eight factors
pointwise and integrating the last two. -/
theorem single (hr : r ∈ P.groups) {x : ℝ} (hx : x ∈ P.slopes r) :
    moment μ (P.F r x) 10 ≤ W ^ (9*(r + η)) := by
  have hc := P.cardinal r hr x hx
  have hs : ∀ᵐ z ∂μ, ‖P.F r x z‖ ≤ W ^ (r + η) :=
    Filter.Eventually.of_forall fun z => ((P.sites r x).pointwise z).trans hc
  have h₂ : moment μ (P.F r x) 2 ≤ W ^ (r + η) := by
    refine le_trans ?_ hc
    simpa using (P.sites r x).rectangle (P.orthogonality r hr x hx)
  have hi := moment_le (by decide : 2 ≤ 10) (P.sites r x).integrable.aestronglyMeasurable
    (P.sites r x).square_integrable hs
  refine hi.2.trans ((mul_le_mul_of_nonneg_left h₂
    (pow_nonneg (Real.rpow_nonneg h.pos.le _) _)).trans_eq ?_)
  rw [← Real.rpow_mul_natCast h.pos.le, ← Real.rpow_add h.pos]
  congr 1
  norm_num
  ring

/-- The square sum of the tenth norms of all rays in one
dyad is bounded using g ^ (9/10) (1 + W²/g²) ^ (1/2). -/
theorem group_le (hr : r ∈ P.groups) : P.group r ≤ W ^ (1 + τ + 4*η) := by
  have hm (x : ℝ) := moment_nonneg μ (P.F r x) 10
  let a := max 0 (2 - 2*r) + 4*η
  let b := 9*(r + η)/5
  have hs : (∑ x ∈ P.slopes r, (moment μ (P.F r x) 10) ^ (1/5 : ℝ)) ≤ W ^ (a + b) := by
    refine (Finset.sum_le_card_nsmul _ _ (W ^ b) ?_).trans ?_
    · intro x hx
      refine (Real.rpow_le_rpow (hm x) (P.single h hr hx) (show (0:ℝ) ≤ 1/5 by norm_num)).trans_eq ?_
      rw [← Real.rpow_mul h.pos.le]
      congr 1
      dsimp [b]
      ring
    · rw [nsmul_eq_mul, Real.rpow_add h.pos a b]
      exact mul_le_mul_of_nonneg_right (P.population h hr) (Real.rpow_nonneg h.pos.le _)
  have hz := Finset.sum_nonneg (s := P.slopes r) fun x _ => Real.rpow_nonneg (hm x) (1/5 : ℝ)
  refine (Real.rpow_le_rpow hz hs (show (0:ℝ) ≤ 1/2 by norm_num)).trans ?_
  rw [← Real.rpow_mul h.pos.le]
  apply Real.rpow_le_rpow_of_exponent_le h.base
  obtain ⟨hr₀,hr₁⟩ := P.sizes r hr
  dsimp [a,b]
  rw [max_def]
  split <;> linarith [h.t,h.loss]

theorem discarded : ∑ r ∈ P.groups, P.group r ≤ W ^ (1 + τ + 5*η) := by
  refine (Finset.sum_le_card_nsmul _ _ _ (fun r hr => P.group_le h hr)).trans ?_
  rw [nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right P.count (Real.rpow_nonneg h.pos.le _)).trans_eq ?_
  rw [← Real.rpow_add h.pos]
  congr 1
  ring

/-- Proposition 2 with explicit losses. The last input is triangle
inequality and cubic square-sum decoupling for the discarded groups,
with the retained term normalized by M₀ = W². Each group on the
right is computed from the actual integrals of its single rays. -/
theorem full_patch {ι : Type*} [Fintype ι] {m : Moments ι}
    (R : Recurrence m W s τ η) (T : Terminal m W s τ η)
    {t : ℝ} (ht : t = W ^ τ) {F : α → ℂ}
    (square : (moment μ F 10) ^ (1/10 : ℝ) ≤ W ^ η *
      (W * (m.total 0 10) ^ (1/10 : ℝ) + ∑ r ∈ P.groups, P.group r)) :
    (moment μ F 10) ^ (1/10 : ℝ) / W ≤ t * W ^ (momentLoss s/10 + 7*η) := by
  have hl : 0 ≤ momentLoss s := by
    unfold momentLoss
    split
    · linarith
    · exact le_max_of_le_left (by linarith [h.hi])
  let a := 1 + τ + momentLoss s/10 + 5*η
  have hr : W * (m.total 0 10) ^ (1/10 : ℝ) ≤ W ^ a := by
    refine (mul_le_mul_of_nonneg_left (R.retained T h ht) h.pos.le).trans ?_
    rw [ht, ← Real.rpow_add h.pos, mul_comm W, ← Real.rpow_add_one h.pos.ne']
    exact Real.rpow_le_rpow_of_exponent_le h.base (by dsimp [a]; linarith [h.loss])
  have hd : (∑ r ∈ P.groups, P.group r) ≤ W ^ a :=
    (P.discarded h).trans (Real.rpow_le_rpow_of_exponent_le h.base (by dsimp [a]; linarith))
  apply (div_le_iff₀ h.pos).mpr
  refine square.trans ((mul_le_mul_of_nonneg_left (h.add hr hd)
    (Real.rpow_nonneg h.pos.le η)).trans_eq ?_)
  rw [ht, ← Real.rpow_add h.pos, ← Real.rpow_add h.pos, ← Real.rpow_add_one h.pos.ne']
  congr 1
  dsimp [a]
  ring

end Rays
end GaussCircle.Envelope
