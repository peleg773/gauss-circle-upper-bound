module

public import GaussCircle.Dual.ScalarSieve
public import GaussCircle.Dual.IntervalSieve

/-! The double large sieve with coefficients of non-unit size and a
row-dependent half-open interval in a third coordinate. -/
set_option maxHeartbeats 1200000
@[expose] public noncomputable section
namespace GaussCircle.Dual.Pair
open Real Finset CommonPrime

variable {α β : Type*} {X Y : ℝ}

theorem collision_mono (S : Finset α) (x : α → ℝ) (yp : 0 < Y) (yx : Y ≤ X) :
    collisionCount S x X ≤ collisionCount S x Y := by
  refine card_le_card fun p h => mem_filter.mpr ⟨(mem_filter.mp h).1,
    (mem_filter.mp h).2.trans (one_div_le_one_div_of_le yp yx)⟩

theorem weighted_sieve {S : Finset α} {I : Finset β} {F : α → β → ℝ} {W A B : ℝ}
    (est : BilinearEstimate S I F W) (a : α → ℂ) (b : β → ℂ)
    (ap : 0 < A) (bp : 0 < B) (ha : ∀ i ∈ S, ‖a i‖ ≤ A) (hb : ∀ j ∈ I, ‖b j‖ ≤ B) :
    ‖∑ i ∈ S, ∑ j ∈ I, a i*b j*osc (F i j)‖ ≤ A*B*W := by
  let c := fun i => a i / (A:ℂ)
  let d := fun j => b j / (B:ℂ)
  have hc (i) (hi : i ∈ S) : ‖c i‖ ≤ 1 := by
    rw [show c i = a i/(A:ℂ) from rfl,norm_div,Complex.norm_real,Real.norm_of_nonneg ap.le,
      div_le_one ap]
    exact ha i hi
  have hd (j) (hj : j ∈ I) : ‖d j‖ ≤ 1 := by
    unfold d
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg bp.le,div_le_one bp]
    exact hb j hj
  have eq : (∑ i ∈ S, ∑ j ∈ I, a i*b j*osc (F i j)) =
      (A:ℂ)*B*(∑ i ∈ S, ∑ j ∈ I, c i*d j*osc (F i j)) := by
    simp only [mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    unfold c d
    have ap' : (A:ℂ) ≠ 0 := by exact_mod_cast ap.ne'
    have bp' : (B:ℂ) ≠ 0 := by exact_mod_cast bp.ne'
    field_simp
  rw [eq,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg ap.le,Real.norm_of_nonneg bp.le]
  exact mul_le_mul_of_nonneg_left (est c d hc hd) (by positivity)

theorem clipped_sieve (S : Finset α) (I : Finset β) (x : α → ℝ) (y : β → ℝ)
    (L R : α → ℝ) (c : β → ℝ) (a : α → ℂ) (b : β → ℂ)
    {D E A B : ℝ} (dp : 0 < D) (ep : 0 < E) (ap : 0 < A) (bp : 0 < B)
    (yp : 1 ≤ Y) (yx : Y ≤ X) (hx : ∀ i ∈ S, |x i| ≤ D) (hy : ∀ j ∈ I, |y j| ≤ E)
    (ha : ∀ i ∈ S, ‖a i‖ ≤ A) (hb : ∀ j ∈ I, ‖b j‖ ≤ B) :
    ‖∑ i ∈ S, ∑ j ∈ I, if L i ≤ c j ∧ c j < R i then
      a i*b j*osc (X*x i*y j) else 0‖ ≤
      8*log (2+I.card:ℝ)*(A*B*(scalarCost D E*√X*
        √(collisionCount S x Y)*√(collisionCount I y Y))) := by
  have cp : 0 ≤ scalarCost D E := by unfold scalarCost; positivity
  refine interval_sieve S I L R c (fun i j => a i*b j*osc (X*x i*y j)) (by positivity) ?_
  intro f g hf hg
  have est := scalar_sieve S I x y dp ep (yp.trans yx) hx hy
  have fa (i) (hi : i ∈ S) : ‖f i*a i‖ ≤ A := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hf i hi)).trans (ha i hi)
  have gb (j) (hj : j ∈ I) : ‖g j*b j‖ ≤ B := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hg j hj)).trans (hb j hj)
  have rw' (i : α) (j : β) : f i*g j*(a i*b j*osc (X*x i*y j)) =
      (f i*a i)*(g j*b j)*osc (X*x i*y j) := by ring
  simp_rw [rw']
  apply (weighted_sieve est (fun i => f i*a i) (fun j => g j*b j) ap bp fa gb).trans
  have h₁ := collision_mono S x (zero_lt_one.trans_le yp) yx
  have h₂ := collision_mono I y (zero_lt_one.trans_le yp) yx
  gcongr

end GaussCircle.Dual.Pair
