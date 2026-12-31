module

public import GaussCircle.Arc
public import GaussCircle.Recovery.CommonPrime.Geometric

/-! Integer interval completion in Lemma 7. A weak order suffices
for open and closed cuts alike, including any ties at the endpoints.
The coordinates of a site are (h, ℓ). -/
set_option maxHeartbeats 1200000
@[expose] public noncomputable section
namespace GaussCircle.Arc.Horizontal
open Finset CommonPrime

theorem interval_label {α : Type*} (S : Finset α) (f : α → ℝ) (q : α → ℤ)
    (ho : ∀ x ∈ S, ∀ y ∈ S, f x ≤ f y ↔ q x ≤ q y) (I : Interval) :
    ∃ l u : ℤ, ∀ x ∈ S, (f x ∈ I.val ↔ l ≤ q x ∧ q x ≤ u) := by
  classical
  let A := S.filter fun x => f x ∈ I.val
  rcases A.eq_empty_or_nonempty with ha | ha
  · refine ⟨1,0,fun x hx => ?_⟩
    have hn : f x ∉ I.val := fun h =>
      (notMem_empty x) (ha ▸ (show x ∈ A from mem_filter.mpr ⟨hx,h⟩))
    simp only [hn, false_iff]
    omega
  obtain ⟨p,hp,lo⟩ := exists_min_image A q ha
  obtain ⟨r,hr,hi⟩ := exists_max_image A q ha
  obtain ⟨ps,pi⟩ := mem_filter.mp hp
  obtain ⟨rs,ri⟩ := mem_filter.mp hr
  refine ⟨q p,q r,fun x hx => ⟨fun h => ?_,fun h => ?_⟩⟩
  · have m : x ∈ A := mem_filter.mpr ⟨hx,h⟩
    exact ⟨lo x m,hi x m⟩
  · exact I.property.out pi ri ⟨(ho p ps x hx).mpr h.1,(ho x hx r rs).mpr h.2⟩

abbrev Site := ℤ × ℤ

def lastLabel (v : ℝ) (p : Site) : ℝ := (p.1:ℝ)-v*p.2
def code (a b : ℤ) (p : Site) := b*p.1-a*p.2

def bounded (S : Finset Site) (L : ℕ) : Prop :=
  ∀ p ∈ S, |p.1| ≤ (L:ℤ) ∧ |p.2| ≤ (L:ℤ)

theorem code_bound {L : ℕ} {p : Site} {a b : ℤ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ 4*(L:ℤ)) (h : |p.1| ≤ (L:ℤ) ∧ |p.2| ≤ (L:ℤ)) :
    |code a b p| ≤ ((8*L^2:ℕ):ℤ) := by
  unfold code
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg (ha.trans hab)]
  exact (add_le_add (mul_le_mul hb h.1 (abs_nonneg _) (by positivity))
    (mul_le_mul (hab.trans hb) h.2 (abs_nonneg _) (by positivity))).trans_eq (by push_cast; ring)

open scoped Classical in
def clip (S : Finset Site) (v : ℝ) (I J : Interval) :=
  S.filter fun p => (p.2:ℝ) ∈ I.val ∧ lastLabel v p ∈ J.val

def term (c : Site → ℂ) (x y : ℝ) (p : Site) :=
  c p * osc (x*p.2+y*p.1)

def poly (S : Finset Site) (c : Site → ℂ) (x y : ℝ) :=
  ∑ p ∈ S, term c x y p

theorem character (a b : ℤ) (c : Site → ℂ) (p : Site) (x y t z : ℝ) :
    osc (t*p.2) * osc (z*code a b p) * term c x y p =
      term c (x+t-z*a) (y+z*b) p := by
  unfold term code
  rw [← osc_add, mul_left_comm, ← osc_add]
  congr 2
  push_cast
  ring

/-- Fourier completion only changes the horizontal arguments of the
polynomial. No freedom to replace its smooth coefficients is required. -/
theorem translation (a b : ℤ) (S : Finset Site) (c : Site → ℂ) (x y : ℝ)
    (F G : Finset ℝ) (d e : ℝ → ℂ) :
    (∑ p ∈ S, (∑ t ∈ F, d t * osc (t*p.2)) *
        (∑ z ∈ G, e z * osc (z*code a b p)) * term c x y p) =
    ∑ t ∈ F, ∑ z ∈ G, d t * e z * poly S c (x+t-z*a) (y+z*b) := by
  calc
    _ = ∑ p ∈ S, ∑ t ∈ F, ∑ z ∈ G, d t * e z * term c (x+t-z*a) (y+z*b) p := by
      refine sum_congr rfl fun p _ => ?_
      rw [sum_mul,sum_mul]
      refine sum_congr rfl fun t _ => ?_
      rw [mul_sum,sum_mul]
      refine sum_congr rfl fun z _ => ?_
      rw [← character]
      ring
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun t _ => ?_
      rw [sum_comm]
      simp only [poly,mul_sum]

end GaussCircle.Arc.Horizontal
