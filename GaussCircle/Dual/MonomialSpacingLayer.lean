module

public import GaussCircle.Dual.MonomialSpacingRatios

/-! Counting near pairs once each gcd is fixed. -/
@[expose] public noncomputable section
namespace GaussCircle.Dual.MonomialSpacing
open Finset

variable {ι : Type*} {A B a b δ : ℝ}

private theorem local_count (S : Finset ι) (q : ι → ℕ × ℕ) (x : ℝ)
    (hB : 0 < B) (hb : 1 ≤ b) (hδ : 0 ≤ δ)
    (data : ∀ i ∈ S, InBox B (q i) ∧ (q i).1.Coprime (q i).2 ∧
      |x - logRatio b (q i)| ≤ δ)
    (inj : Set.InjOn q S) :
    (S.card : ℝ) ≤ 1 + 2*δ*B^2 := by
  classical
  let f (i : ι) := logRatio b (q i)
  have inj' : Set.InjOn f S := by
    intro i hi j hj eq
    have u := data i hi
    have v := data j hj
    exact inj hi hj (logRatio_injective hb u.1 v.1 u.2.1 v.2.1 eq)
  have gap : 0 < (B^2)⁻¹ := by positivity
  have count : ((S.image f).card : ℝ) * (B^2)⁻¹ ≤ x+δ - (x-δ) + (B^2)⁻¹ := by
    apply Envelope.packing _ (by linarith only [hδ, gap])
    · intro y hy
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hy
      obtain ⟨l, u⟩ := abs_le.mp (data i hi).2.2
      unfold f
      constructor <;> linarith only [l, u]
    · intro y hy z hz lt
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hy
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hz
      exact logRatio_gap hb (data i hi).1 (data j hj).1 lt
  rw [card_image_of_injOn inj'] at count
  apply (mul_le_mul_iff_left₀ gap).mp
  refine count.trans_eq ?_
  field_simp
  ring

private theorem oriented (S : Finset ι) (p q : ι → ℕ × ℕ)
    (hA : 0 < A) (hB : 0 < B) (hb : 1 ≤ b) (hδ : 0 ≤ δ)
    (data : ∀ i ∈ S, InBox A (p i) ∧ InBox B (q i) ∧ (q i).1.Coprime (q i).2 ∧
      |logRatio a (p i) - logRatio b (q i)| ≤ δ)
    (inj : ∀ i ∈ S, ∀ j ∈ S, p i = p j → q i = q j → i = j) :
    (S.card : ℝ) ≤ A^2 * (1 + 2*δ*B^2) := by
  let J := Icc 1 ⌊A⌋₊
  have maps : Set.MapsTo p S (J ×ˢ J : Finset _) := by
    intro i hi
    have h := (data i hi).1
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨h.pos₁, Nat.le_floor h.le₁⟩,
      mem_Icc.mpr ⟨h.pos₂, Nat.le_floor h.le₂⟩⟩
  have card : ((J ×ˢ J).card : ℝ) ≤ A^2 := by
    rw [card_product, Nat.cast_mul, sq]
    have hJ : (J.card : ℝ) ≤ A := by
      simp only [J, Nat.card_Icc, Nat.add_sub_cancel]
      exact Nat.floor_le hA.le
    exact mul_le_mul hJ hJ (Nat.cast_nonneg _) hA.le
  rw [card_eq_sum_card_fiberwise maps, Nat.cast_sum]
  refine (sum_le_sum (g := fun _ => 1 + 2*δ*B^2) ?_).trans ?_
  · intro r _
    apply local_count _ q (logRatio a r) hB hb hδ
    · intro i hi
      obtain ⟨mem, eq⟩ := mem_filter.mp hi
      rw [← eq]
      exact (data i mem).2
    · intro i hi j hj
      obtain ⟨mi, ei⟩ := mem_filter.mp hi
      obtain ⟨mj, ej⟩ := mem_filter.mp hj
      exact inj i mi j mj (ei.trans ej.symm)
  · rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right card (by positivity)

/-- Use the shorter side for the free ratio, giving a diagonal term
at most A B. The interval term is symmetric. -/
theorem reduced_count (S : Finset ι) (p q : ι → ℕ × ℕ)
    (hA : 0 < A) (hB : 0 < B) (ha : 1 ≤ a) (hb : 1 ≤ b) (hδ : 0 ≤ δ)
    (data : ∀ i ∈ S, (InBox A (p i) ∧ (p i).1.Coprime (p i).2) ∧
      (InBox B (q i) ∧ (q i).1.Coprime (q i).2) ∧
      |logRatio a (p i) - logRatio b (q i)| ≤ δ)
    (inj : ∀ i ∈ S, ∀ j ∈ S, p i = p j → q i = q j → i = j) :
    (S.card : ℝ) ≤ A*B + 2*δ*(A*B)^2 := by
  rcases le_total A B with h | h
  · have bound := oriented (a := a) S p q hA hB hb hδ (fun i hi => by
      obtain ⟨u, v, e⟩ := data i hi
      exact ⟨u.1, v.1, v.2, e⟩) inj
    exact bound.trans (by linarith only [mul_le_mul_of_nonneg_left h hA.le])
  · have bound := oriented (a := b) S q p hB hA ha hδ (fun i hi => by
      obtain ⟨u, v, e⟩ := data i hi
      exact ⟨v.1, u.1, u.2, (abs_sub_comm ..).trans_le e⟩)
      (fun i hi j hj e f => inj i hi j hj f e)
    exact bound.trans (by linarith only [mul_le_mul_of_nonneg_right h hB.le])

private theorem recover {p q : ℕ × ℕ} (h : factor p = factor q) (e : reduce p = reduce q) :
    p = q := by
  have hp := restore p
  rw [h, e, restore] at hp
  exact hp.symm

/-- The slice where both gcds are specified. -/
theorem layer_count (S : Finset ι) (p q : ι → ℕ × ℕ)
    (hA : 0 < A) (hB : 0 < B) (ha : 1 ≤ a) (hb : 1 ≤ b) (hδ : 0 ≤ δ)
    {d e : ℕ} (hd : 0 < d) (he : 0 < e)
    (data : ∀ i ∈ S, InBox A (p i) ∧ InBox B (q i) ∧
      |logRatio a (p i) - logRatio b (q i)| ≤ δ ∧ factor (p i) = d ∧ factor (q i) = e)
    (inj : ∀ i ∈ S, ∀ j ∈ S, p i = p j → q i = q j → i = j) :
    (S.card : ℝ) ≤ A / d * (B / e) + 2*δ*(A / d * (B / e))^2 := by
  apply reduced_count S (fun i => reduce (p i)) (fun i => reduce (q i))
    (by positivity) (by positivity) ha hb hδ
  · intro i hi
    obtain ⟨u, v, h, rfl, rfl⟩ := data i hi
    exact ⟨u.reduced, v.reduced, by rw [u.logRatio_reduce, v.logRatio_reduce]; exact h⟩
  · intro i hi j hj x y
    obtain ⟨_, _, _, di, ei⟩ := data i hi
    obtain ⟨_, _, _, dj, ej⟩ := data j hj
    exact inj i hi j hj (recover (di.trans dj.symm) x) (recover (ei.trans ej.symm) y)

end GaussCircle.Dual.MonomialSpacing
