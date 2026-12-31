module

public import GaussCircle.Dual.MonomialSpacingLayer
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.Analysis.PSeries

/-! Sum the two gcds separately. Only the diagonal term incurs
harmonic sums. The volume term has two convergent inverse-square sums. -/
@[expose] public noncomputable section
namespace GaussCircle.Dual.MonomialSpacing
open Finset Real

variable {ι : Type*} {A B a b δ : ℝ}

private theorem sum_linear (hA : 0 < A) :
    ∑ d ∈ Icc 1 ⌊A⌋₊, A / (d : ℝ) ≤ A * (1 + log (1+A)) := by
  simp_rw [div_eq_mul_inv, ← mul_sum]
  apply mul_le_mul_of_nonneg_left _ hA.le
  have h := harmonic_le_one_add_log ⌊A⌋₊
  rw [harmonic_eq_sum_Icc, Rat.cast_sum] at h
  simp only [Rat.cast_inv, Rat.cast_natCast] at h
  apply h.trans
  by_cases hz : ⌊A⌋₊ = 0
  · rw [hz, Nat.cast_zero, log_zero]
    exact add_le_add_right (log_nonneg (by linarith)) _
  · have hp := Nat.cast_pos (α := ℝ) |>.mpr (Nat.pos_of_ne_zero hz)
    exact add_le_add_right (log_le_log hp ((Nat.floor_le hA.le).trans (by linarith))) _

private theorem sum_square (A : ℝ) :
    ∑ d ∈ Icc 1 ⌊A⌋₊, (A / (d : ℝ))^2 ≤ A^2 * 2 := by
  simp_rw [div_pow, div_eq_mul_inv, ← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg A)
  rw [show Icc 1 ⌊A⌋₊ = Ioo 0 (⌊A⌋₊ + 1) by
    ext i; simp only [mem_Icc, mem_Ioo]; omega]
  simpa only [Nat.cast_zero, zero_add, div_one] using
    (sum_Ioo_inv_sq_le (α := ℝ) 0 (⌊A⌋₊+1))

private theorem separate (s t : Finset ℕ) (f g : ℕ → ℝ) :
    ∑ w ∈ s ×ˢ t, f w.1 * g w.2 = (∑ i ∈ s, f i) * ∑ j ∈ t, g j := by
  rw [sum_product, sum_mul]
  exact sum_congr rfl (fun i _ => (mul_sum t g (f i)).symm)

/-- Logarithmic spacing for two independent positive integer ratios,
with arbitrary real exponents at least one. Each index specifies one
ordered quadruple, and distinct indices must give distinct quadruples. -/
theorem log_count (S : Finset ι) (p q : ι → ℕ × ℕ)
    (hA : 0 < A) (hB : 0 < B) (ha : 1 ≤ a) (hb : 1 ≤ b) (hδ : 0 ≤ δ)
    (data : ∀ i ∈ S, InBox A (p i) ∧ InBox B (q i) ∧
      |logRatio a (p i) - logRatio b (q i)| ≤ δ)
    (inj : ∀ i ∈ S, ∀ j ∈ S, p i = p j → q i = q j → i = j) :
    (S.card : ℝ) ≤ A*B*(1 + log (1+A))*(1 + log (1+B)) + 8*δ*(A*B)^2 := by
  let D := Icc 1 ⌊A⌋₊
  let E := Icc 1 ⌊B⌋₊
  let key (i : ι) := (factor (p i), factor (q i))
  have maps : Set.MapsTo key S (D ×ˢ E : Finset _) := by
    intro i hi
    obtain ⟨u, v, _⟩ := data i hi
    exact mem_product.mpr ⟨u.factor_mem, v.factor_mem⟩
  let f (d : ℕ) := A / (d : ℝ)
  let g (e : ℕ) := B / (e : ℝ)
  rw [card_eq_sum_card_fiberwise maps, Nat.cast_sum]
  apply le_trans (b := ∑ w ∈ D ×ˢ E, (f w.1 * g w.2 + 2*δ*((f w.1)^2 * (g w.2)^2)))
  · apply sum_le_sum
    rintro ⟨d,e⟩ h
    obtain ⟨hd, he⟩ := mem_product.mp h
    rw [← mul_pow]
    refine layer_count _ p q hA hB ha hb hδ (mem_Icc.mp hd).1 (mem_Icc.mp he).1 ?_ ?_
    · intro i hi
      obtain ⟨mem, eq⟩ := mem_filter.mp hi
      obtain ⟨u, v, l⟩ := data i mem
      exact ⟨u, v, l, congrArg Prod.fst eq, congrArg Prod.snd eq⟩
    · intro i hi j hj
      exact inj i (mem_filter.mp hi).1 j (mem_filter.mp hj).1
  · rw [sum_add_distrib, separate D E f g, ← mul_sum,
      separate D E (fun d => (f d)^2) (fun e => (g e)^2)]
    apply add_le_add
    · have hp : 0 ≤ A * (1 + log (1+A)) :=
        mul_nonneg hA.le (add_nonneg zero_le_one (log_nonneg (by linarith)))
      refine (mul_le_mul (sum_linear hA) (sum_linear hB)
        (sum_nonneg fun i _ => by positivity) hp).trans_eq ?_
      ring
    · refine (mul_le_mul_of_nonneg_left (mul_le_mul (sum_square A) (sum_square B)
        (sum_nonneg fun i _ => sq_nonneg _) (by positivity)) (by positivity : 0 ≤ 2*δ)).trans_eq ?_
      ring

end GaussCircle.Dual.MonomialSpacing
