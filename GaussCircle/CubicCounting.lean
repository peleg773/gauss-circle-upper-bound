module

public import GaussCircle.CubicBox
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Prod

/-! Counting (45) with explicit constants. First count the diagonal by
the integer lift alone. For a < b we count fibers over (l,k), retaining the
actual rounded power function at the end. -/

@[expose] public noncomputable section
namespace GaussCircle.Cubic

open Real Finset
open scoped Classical

def integers (u v : ℝ) : Finset ℤ := Icc ⌈u⌉ ⌊v⌋

theorem mem_integers {u v : ℝ} {i : ℤ} :
    i ∈ integers u v ↔ u ≤ (i:ℝ) ∧ (i:ℝ) ≤ v := by
  simp [integers, Int.ceil_le, Int.le_floor]

theorem count_integers {u v : ℝ} (h : u ≤ v) :
    ((integers u v).card : ℝ) ≤ v-u+1 := by
  have hle : ⌈u⌉ ≤ ⌊v⌋ + 1 := by
    rw [Int.ceil_le, Int.cast_add, Int.cast_one]
    exact h.trans (Int.lt_floor_add_one _).le
  have hh : ((integers u v).card : ℝ) = (⌊v⌋:ℝ) + 1 - (⌈u⌉:ℝ) := by
    unfold integers
    exact_mod_cast (Int.card_Icc_of_le _ _ hle)
  rw [hh]
  linarith [Int.floor_le v, Int.le_ceil u]

def near (x r : ℝ) := integers (x-r) (x+r)

theorem mem_near {i : ℤ} {x r : ℝ} :
    i ∈ near x r ↔ |(i:ℝ)-x| ≤ r := by
  rw [near, mem_integers, abs_le]
  constructor <;> intro h <;> constructor <;> linarith

theorem count_near (x : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    ((near x r).card : ℝ) ≤ 1 + 2*r := by
  exact (count_integers (show x-r ≤ x+r by linarith)).trans (by linarith)

theorem count_cover {α β : Type*} {s : Finset α} {t : Finset β}
    (f : β → Finset α) (B : β → ℝ)
    (cover : ∀ x ∈ s, ∃ y ∈ t, x ∈ f y)
    (size : ∀ y ∈ t, ((f y).card:ℝ) ≤ B y) :
    (s.card:ℝ) ≤ ∑ y ∈ t, B y := by
  have sub : s ⊆ t.biUnion f := fun x hx => mem_biUnion.mpr (cover x hx)
  have h := (card_le_card sub).trans card_biUnion_le
  apply le_trans _ (sum_le_sum size)
  exact_mod_cast h

theorem count_cover_const {α β : Type*} {s : Finset α} {t : Finset β}
    (f : β → Finset α) (B : ℝ)
    (cover : ∀ x ∈ s, ∃ y ∈ t, x ∈ f y)
    (size : ∀ y ∈ t, ((f y).card:ℝ) ≤ B) :
    (s.card:ℝ) ≤ (t.card:ℝ) * B := by
  simpa only [sum_const, nsmul_eq_mul] using count_cover f (fun _ => B) cover size

namespace Box

variable (s : Box)

def pairs (a b : ℤ) : Finset (ℤ × ℤ) :=
  (s.frequencies ×ˢ s.frequencies).filter fun p => s.fits a b p.1 p.2

def partners (a q : ℤ) : Finset ℤ := s.frequencies.filter fun q' => s.fits a a q q'

def lifts (a q l : ℤ) : Finset ℤ :=
  s.frequencies.filter fun q' => |F (coeff s.T a) q' - F (coeff s.T a) q - l| ≤ s.X

variable {s} {a b q q' : ℤ}

theorem mem_pairs {p : ℤ × ℤ} :
    p ∈ s.pairs a b ↔ (p.1 ∈ s.frequencies ∧ p.2 ∈ s.frequencies) ∧ s.fits a b p.1 p.2 := by
  simp [pairs]

/-- For fixed a,q and integer lift, every other solution lies in a single
interval of radius 512UX/Z around any one solution. -/
theorem count_lifts (ha : a ∈ s.harmonics) (q l : ℤ) :
    ((s.lifts a q l).card:ℝ) ≤ 1 + 1024*s.U*s.X/s.Z := by
  have hu := s.Upos
  have hx := s.Xpos
  have hz := s.Zpos
  rcases (s.lifts a q l).eq_empty_or_nonempty with hh | ⟨i, hi⟩
  · rw [hh, card_empty, Nat.cast_zero]
    positivity
  obtain ⟨hi', hi''⟩ := mem_filter.mp hi
  have hr : 0 ≤ 512*s.U*s.X/s.Z := by positivity
  apply le_trans _ (show ((near i (512*s.U*s.X/s.Z)).card:ℝ) ≤ 1 + 1024*s.U*s.X/s.Z from
    (count_near _ hr).trans (by ring_nf; exact le_rfl))
  apply Nat.cast_le.mpr
  apply card_le_card
  intro j hj
  obtain ⟨hj', hj''⟩ := mem_filter.mp hj
  rw [mem_near]
  have hf := (F_bounds ha hi').1
  have h₁ : |F (coeff s.T a) j - F (coeff s.T a) i| ≤ F (coeff s.T a) i * (64*s.X/s.Z) := by
    have ht : |F (coeff s.T a) j - F (coeff s.T a) i| ≤ 2*s.X := by
      rw [abs_le] at hi'' hj'' ⊢
      constructor <;> linarith
    apply ht.trans
    rw [← mul_div_assoc, le_div_iff₀ hz]
    linarith [mul_le_mul_of_nonneg_right hf hx]
  have h₂ : 64*s.X/s.Z ≤ 1/2 := by
    have he : (s.W/s.U)^2 ≤ (1/372:ℝ)^2 :=
      pow_le_pow_left₀ s.ratio_small.1.le s.ratio_small.2 2
    rw [div_le_iff₀ hz]
    linarith [s.quad, mul_le_mul_of_nonneg_left he hz.le]
  apply (inverse_error (c_pos ha) (q_pos hi') (q_pos hj') h₁ h₂).1.trans
  rw [← mul_div_assoc, div_le_div_iff_of_pos_right hz]
  linarith [mul_le_mul_of_nonneg_right (mem_frequencies.mp hi').2 hx]

theorem count_partners (ha : a ∈ s.harmonics) (hq : q ∈ s.frequencies) :
    ((s.partners a q).card:ℝ) ≤ (1 + 1000*s.Z*(s.W/s.U)) * (1 + 1024*s.U*s.X/s.Z) := by
  have hu := s.Upos
  have hw := s.Wpos
  have hz := s.Zpos
  have hx := q_pos hq
  let R := 500*s.Z*(s.W/s.U)
  have hR : 0 ≤ R := by unfold R; positivity
  apply le_trans (b := ((near 0 R).card:ℝ) * (1 + 1024*s.U*s.X/s.Z))
  · apply count_cover_const (s.lifts a q) _ _ (fun l _ => count_lifts ha q l)
    intro j hj
    obtain ⟨hj', ⟨l, hl⟩, ht⟩ := mem_filter.mp hj
    refine ⟨l, mem_near.mpr ?_, mem_filter.mpr ⟨hj', hl⟩⟩
    have hb := (transport (c_pos ha) hx (q_pos hj')).trans
      (mul_le_mul_of_nonneg_left (ht.trans s.cub) hx.le)
    have hh : (q:ℝ)*(s.Z/(64*s.U)*(s.W/s.U)) ≤ s.Z*(s.W/s.U) := by
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ s.ratio_small.1.le
      rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < 64*s.U)]
      linarith [mul_le_mul_of_nonneg_right (mem_frequencies.mp hq).2 hz.le, mul_pos hu hz]
    have he : (s.W/s.U)^2 ≤ s.W/s.U := by nlinarith [s.ratio_small.1, s.ratio_small.2]
    have hX : s.X ≤ s.Z*(s.W/s.U) := by
      linarith [s.quad, mul_le_mul_of_nonneg_left he hz.le, mul_pos hz s.ratio_small.1]
    have hd := hb.trans hh
    unfold R
    rw [abs_le] at hd hl ⊢
    constructor <;> linarith [mul_pos hz s.ratio_small.1]
  · have hX := s.Xpos
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact (count_near _ hR).trans (by unfold R; linarith)

theorem count_frequencies (s : Box) : (s.frequencies.card:ℝ) ≤ 3*s.U := by
  have hu : 1 ≤ s.U := by
    linarith [s.small, s.Wge, mul_le_mul_of_nonneg_right s.Hge s.Wpos.le]
  exact (count_integers (show s.U/100 ≤ 2*s.U by linarith)).trans (by linarith)

theorem count_harmonics (s : Box) : (s.harmonics.card:ℝ) ≤ 2*s.H := by
  have sub : s.harmonics ⊆ integers s.H (2*s.H) := by
    intro a ha
    obtain ⟨h, h'⟩ := mem_harmonics.mp ha
    exact mem_integers.mpr ⟨h, h'.le⟩
  apply (Nat.cast_le.mpr (card_le_card sub)).trans
  exact (count_integers (show s.H ≤ 2*s.H by linarith [s.Hge])).trans (by linarith [s.Hge])

theorem count_diagonal (ha : a ∈ s.harmonics) :
    ((s.pairs a a).card:ℝ) ≤ 3*s.U * ((1 + 1000*s.Z*(s.W/s.U)) * (1 + 1024*s.U*s.X/s.Z)) := by
  apply le_trans (b := (s.frequencies.card:ℝ) * ((1 + 1000*s.Z*(s.W/s.U)) * (1 + 1024*s.U*s.X/s.Z)))
  · apply count_cover_const (fun q => (s.partners a q).image (fun i => (q,i)))
    · intro p hp
      obtain ⟨⟨h₁, h₂⟩, h⟩ := mem_pairs.mp hp
      exact ⟨p.1, h₁, mem_image.mpr ⟨p.2, mem_filter.mpr ⟨h₂, h⟩, rfl⟩⟩
    · intro q hq
      exact (Nat.cast_le.mpr card_image_le).trans (count_partners ha hq)
  · have hu := s.Upos
    have hw := s.Wpos
    have hz := s.Zpos
    have hx := s.Xpos
    exact mul_le_mul_of_nonneg_right s.count_frequencies (by positivity)

variable (s)

/-- Integer ℓ window and tolerance in (47). -/
def window (d : ℝ) := integers (d*s.Z/64) (500*d*s.Z)
def tolerance (d : ℝ) := 180*(s.W^2/s.U)/d

/-- The only remaining one-dimensional spacing count. All eligible k are
counted, including when the tolerance exceeds 1/2. -/
def rounded (a b : ℤ) : ℝ :=
  let d := gap a b
  ∑ l ∈ s.window d, ((near (d*center (coeff s.T a) d l) (s.tolerance d)).card : ℝ)

def candidates (a b l : ℤ) : Finset (ℤ × ℤ) :=
  let d := gap a b
  let q₀ := center (coeff s.T a) d l
  (near (d*q₀) (s.tolerance d)).biUnion fun k =>
    (near q₀ (24*s.W/d)).image fun i => (i,i+k)

variable {s}

/-- For fixed l,k there are at most 1+48W/d choices for q; q' is determined. -/
theorem count_candidates (hd : 0 < gap a b) (l : ℤ) :
    ((s.candidates a b l).card:ℝ) ≤
      ((near (gap a b*center (coeff s.T a) (gap a b) l) (s.tolerance (gap a b))).card : ℝ) *
      (1 + 48*s.W/gap a b) := by
  have hW := s.Wpos
  unfold candidates
  dsimp only
  apply count_cover_const (fun k =>
    (near (center (coeff s.T a) (gap a b) l) (24*s.W/gap a b)).image fun i => (i,i+k))
  · intro p hp
    exact mem_biUnion.mp hp
  · intro k _
    apply (Nat.cast_le.mpr card_image_le).trans
    exact (count_near _ (by positivity : 0 ≤ 24*s.W/gap a b)).trans (by
      rw [← mul_div_assoc]; exact le_of_eq (by ring))

/-- Off-diagonal reduction to integer differences on the power curve. -/
theorem count_off (ha : a ∈ s.harmonics) (hb : b ∈ s.harmonics) (hab : a < b) :
    ((s.pairs a b).card:ℝ) ≤ s.rounded a b * (1 + 48*s.W/gap a b) := by
  unfold rounded
  dsimp only
  rw [sum_mul]
  apply count_cover (s.candidates a b)
  · rintro ⟨i,j⟩ hp
    obtain ⟨⟨hi, hj⟩, ht⟩ := mem_pairs.mp hp
    obtain ⟨l, hl, hl', _, hq, hk⟩ := invert ha hb hab hi hj ht
    refine ⟨l, mem_integers.mpr ⟨hl, hl'⟩, mem_biUnion.mpr ⟨j-i, mem_near.mpr ?_,
      mem_image.mpr ⟨i, mem_near.mpr hq, ?_⟩⟩⟩
    · rw [Int.cast_sub]
      exact hk
    · simp
  · exact fun l _ => count_candidates (gap_bounds ha hb hab).1 l

/-- Unconditional bound, also useful at large rounding tolerance. -/
theorem rounded_trivial (s : Box) (hd : 0 < gap a b) :
    s.rounded a b ≤ (500*gap a b*s.Z + 1) * (1 + 2*s.tolerance (gap a b)) := by
  have hZ := s.Zpos
  have hU := s.Upos
  have ht : 0 ≤ s.tolerance (gap a b) := by unfold tolerance; positivity
  have hh : gap a b*s.Z/64 ≤ 500*gap a b*s.Z := by linarith [mul_pos hd hZ]
  unfold rounded
  dsimp only
  apply le_trans (sum_le_sum (fun l _ => count_near _ ht))
  rw [sum_const, nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact (count_integers hh).trans (by linarith [mul_pos hd hZ])

end Box
end GaussCircle.Cubic
