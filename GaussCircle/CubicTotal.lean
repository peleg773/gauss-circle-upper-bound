module

public import GaussCircle.CubicCounting
public import Mathlib.NumberTheory.Harmonic.Bounds

/-! From rounded differences to the complete ordered pair count B.
We sum over b-a directly, losing at most a single logarithm. -/

@[expose] public noncomputable section
namespace GaussCircle.Cubic.Box

open Finset Real
open scoped Classical

variable (s : Box)

/-- The full ordered count in (45). -/
def B : ℝ := ∑ a ∈ s.harmonics, ∑ b ∈ s.harmonics, ((s.pairs a b).card:ℝ)

def diagonalBound : ℝ :=
  3*s.U * ((1 + 1000*s.Z*(s.W/s.U)) * (1 + 1024*s.U*s.X/s.Z))

private theorem pair_flip (a b : ℤ) :
    ((s.pairs a b).card : ℝ) ≤ (s.pairs b a).card := by
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn Prod.swap
  · intro p hp
    obtain ⟨⟨hi, hj⟩, ⟨l, hl⟩, ht⟩ := mem_pairs.mp hp
    apply mem_pairs.mpr
    refine ⟨⟨hj, hi⟩, ⟨-l, ?_⟩, ?_⟩
    · rw [Int.cast_neg, show ∀ x y z : ℝ, x-y- -z = -(y-x-z) from fun _ _ _ => by ring, abs_neg]
      exact hl
    · rw [abs_sub_comm]
      exact ht
  · exact Prod.swap_injective.injOn

variable {s} {a b : ℤ} {R : ℝ}

private theorem one_pair (ha : a ∈ s.harmonics) (hb : b ∈ s.harmonics) (hab : a < b)
    (hR : 0 ≤ R) (hr : s.rounded a b ≤ R) :
    ((s.pairs a b).card:ℝ) ≤ 3038*R*s.H*s.W*((b:ℝ)-a)⁻¹ := by
  obtain ⟨hd, hd', hb', _⟩ := gap_bounds ha hb hab
  have hw := s.Wpos
  have hq : 0 < (b:ℝ) - a := sub_pos.mpr (by exact_mod_cast hab)
  apply (count_off ha hb hab).trans
  calc
    _ ≤ R * (49*s.W/gap a b) := by
      apply (mul_le_mul_of_nonneg_right hr (by positivity : 0 ≤ 1+48*s.W/gap a b)).trans
      apply mul_le_mul_of_nonneg_left _ hR
      rw [add_div' _ _ _ hd.ne', div_le_div_iff_of_pos_right hd]
      linarith [s.Wge]
    _ ≤ _ := by
      rw [← mul_div_assoc, ← div_eq_mul_inv, div_le_div_iff₀ hd hq]
      linarith [mul_le_mul_of_nonneg_left hb' (show 0 ≤ R*s.W by positivity)]

private theorem upper_row (ha : a ∈ s.harmonics) (hR : 0 ≤ R)
    (hr : ∀ b ∈ s.harmonics, a < b → s.rounded a b ≤ R) :
    (∑ b ∈ s.harmonics with a < b, ((s.pairs a b).card:ℝ)) ≤
      3038*R*s.H*s.W*(1+log s.H) := by
  let A := s.harmonics.filter (a < ·)
  let f (b : ℤ) := (b-a).toNat
  have hf (b : ℤ) (hb : b ∈ A) : (f b:ℝ) = (b:ℝ)-a := by
    have hl := (mem_filter.mp hb).2
    unfold f
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega), Int.cast_sub]
  have sub : A.image f ⊆ Icc 1 ⌊s.H⌋₊ := by
    intro i hi
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hi
    obtain ⟨hb', hab⟩ := mem_filter.mp hb
    rw [mem_Icc, Nat.le_floor_iff s.Hpos.le, hf b hb]
    exact ⟨by unfold f; omega, by linarith [(mem_harmonics.mp ha).1, (mem_harmonics.mp hb').2]⟩
  have hinj : Set.InjOn f A := by
    intro x hx y hy hxy
    have ha' := (mem_filter.mp hx).2
    have hb' := (mem_filter.mp hy).2
    unfold f at hxy
    omega
  have hw : (∑ b ∈ A, ((b:ℝ)-a)⁻¹) ≤ 1 + log s.H := by
    have h := harmonic_floor_le_one_add_log s.H s.Hge
    simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at h
    apply le_trans _ h
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => by positivity))
    rw [sum_image hinj]
    exact le_of_eq (sum_congr rfl fun b hb => by rw [hf b hb])
  have hH := s.Hpos
  have hW := s.Wpos
  apply le_trans _ (mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ 3038*R*s.H*s.W))
  rw [mul_sum]
  apply sum_le_sum
  intro b hb
  obtain ⟨hb', hab⟩ := mem_filter.mp hb
  exact one_pair ha hb' hab hR (hr _ hb' hab)

/-- A uniform upper bound R for the number of (l,k) for each harmonic
pair gives B ≤ diagonal + 12152 H² W R (1+log H). In the application
R has size Z times the discrepancy T^(-η₁), up to subpower losses. -/
theorem total (s : Box) (hR : 0 ≤ R)
    (hr : ∀ a ∈ s.harmonics, ∀ b ∈ s.harmonics, a < b → s.rounded a b ≤ R) :
    s.B ≤ 2*s.H*s.diagonalBound + 12152*s.H^2*s.W*R*(1 + log s.H) := by
  let D := s.diagonalBound
  let C := 3038*R*s.H*s.W*(1+log s.H)
  let u := fun (a b : ℤ) => if a < b then ((s.pairs a b).card:ℝ) else 0
  have hC : 0 ≤ C := by
    have hw := s.Wpos
    have hh := s.Hpos
    have hl := log_nonneg s.Hge
    unfold C
    positivity
  have hD : 0 ≤ D := by
    have hw := s.Wpos
    have hu := s.Upos
    have hz := s.Zpos
    have hx := s.Xpos
    unfold D diagonalBound
    positivity
  have hu : (∑ a ∈ s.harmonics, ∑ b ∈ s.harmonics, u a b) ≤ 2*s.H*C := by
    apply le_trans _ (mul_le_mul_of_nonneg_right s.count_harmonics hC)
    rw [← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro a ha
    simpa only [sum_filter, u] using upper_row ha hR (hr _ ha)
  have hv : (∑ a ∈ s.harmonics, ∑ b ∈ s.harmonics, u b a) ≤ 2*s.H*C := by
    rw [sum_comm]; exact hu
  have hd : (∑ a ∈ s.harmonics, ∑ b ∈ s.harmonics, if a = b then D else 0) ≤ 2*s.H*D := by
    apply le_trans _ (mul_le_mul_of_nonneg_right s.count_harmonics hD)
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun a ha => by simp [ha]
  have hh (a : ℤ) (ha : a ∈ s.harmonics) (b : ℤ) :
      ((s.pairs a b).card:ℝ) ≤ (if a = b then D else 0) + u a b + u b a := by
    rcases lt_trichotomy a b with h | rfl | h
    · simp [u, h, h.ne, h.not_gt]
    · simpa [u, D, diagonalBound] using count_diagonal ha
    · simpa [u, h, h.ne', h.not_gt] using s.pair_flip a b
  apply le_trans (sum_le_sum fun a ha => sum_le_sum fun b _ => hh a ha b)
  simp_rw [sum_add_distrib]
  apply (add_le_add (add_le_add hd hu) hv).trans
  unfold C D
  exact le_of_eq (by ring)

end GaussCircle.Cubic.Box
