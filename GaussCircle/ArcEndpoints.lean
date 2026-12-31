module

public import GaussCircle.ArcSaddle
import GaussCircle.VanDerCorputSecond

/-! Endpoint changes for the third transformation on p. 24. -/
@[expose] public noncomputable section
namespace GaussCircle.Arc

open Finset
open scoped Classical

variable {ℓ u v ω K d₀ C : ℝ} {s : Finset ℤ} {z : ℤ → ℝ}

/-- A lower bound for the drop in the reference point between two frequencies.
The excess over the linear bound is a square. -/
theorem kZero_separation {x y : ℝ} (hu : 0 < u) (hx : 0 < x) (hy : 0 < y) :
    2*(y-x)*kZero u y ≤ (kZero u x - kZero u y)*x := by
  rw [← sub_nonneg, show (kZero u x - kZero u y)*x - 2*(y-x)*kZero u y =
    u*(y-x)^2/(x*y^2) by unfold kZero; field_simp; ring]
  positivity

private theorem endpoint_span {x y : ℝ} (hu : 0 < u) (hK : 0 < K) (hC : 0 < C)
    (hx : 0 < x) (hxy : x ≤ y) (hx' : x ≤ C*d₀) (hy : K/C ≤ kZero u y)
    (hdrop : kZero u x - kZero u y ≤ 8*C) :
    y-x ≤ 4*C^3*d₀/K := by
  have h : 2*(y-x)*(K/C) ≤ 8*C*(C*d₀) := calc
    _ ≤ 2*(y-x)*kZero u y :=
      mul_le_mul_of_nonneg_left hy (mul_nonneg (by norm_num) (sub_nonneg.mpr hxy))
    _ ≤ (kZero u x - kZero u y)*x := kZero_separation hu hx (hx.trans_le hxy)
    _ ≤ _ := mul_le_mul hdrop hx' hx.le (by positivity)
  rw [← mul_div_assoc, div_le_iff₀ hC] at h
  rw [le_div_iff₀ hK]
  linarith only [h]

private theorem endpoint_near {x y t : ℝ} (hω : |ω| ≤ C) (h : |x-y| ≤ 4*|ω|)
    (ht : t ∈ Set.uIcc x y) : t-4*C ≤ y ∧ y ≤ t+4*C := by
  obtain ⟨hl,hr⟩ := abs_le.mp h
  rcases Set.mem_uIcc.mp ht with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;> constructor <;> linarith

/-- The dual integers for which the closed segment from the saddle to the
reference point meets the cut at t. This includes ties at either end. -/
def endpointHits (s : Finset ℤ) (ℓ u v : ℝ) (z : ℤ → ℝ) (t : ℝ) : Finset ℤ :=
  s.filter fun i =>
    let d := (i:ℝ)/ℓ - v
    t ∈ Set.uIcc (kStar u d (z i)) (kZero u d)

/-- Cost of changing one endpoint, uniformly in its position and in v. -/
theorem endpoint_count (t : ℝ) (hℓ : 0 < ℓ) (hu : 0 < u) (hK : 0 < K)
    (hd₀ : 0 < d₀) (hC : 1 ≤ C) (hω : |ω| ≤ C)
    (hband : ∀ i ∈ s, let d := (i:ℝ)/ℓ - v
                     0 < d ∧ d ≤ C*d₀ ∧ K/C ≤ kZero u d)
    (hmove : ∀ i ∈ s, let d := (i:ℝ)/ℓ - v
                     |kStar u d (z i) - kZero u d| ≤ 4*|ω|) :
    ((endpointHits s ℓ u v z t).card : ℝ) ≤ 1 + 4*C^3*(ℓ*d₀/K) := by
  have hC' := zero_lt_one.trans_le hC
  rw [add_comm]
  apply VanDerCorput.card_le_of_span (by positivity)
  intro i hi j hj hij
  obtain ⟨hi,hit⟩ := mem_filter.mp hi
  obtain ⟨hj,hjt⟩ := mem_filter.mp hj
  obtain ⟨hxi,hxi',_⟩ := hband i hi
  have hxy := sub_le_sub
    (div_le_div_of_nonneg_right (Int.cast_le.mpr hij : (i:ℝ) ≤ j) hℓ.le) (le_refl v)
  have hdrop := sub_le_sub (endpoint_near hω (hmove i hi) hit).2
    (endpoint_near hω (hmove j hj) hjt).1
  have h := endpoint_span hu hK hC' hxi hxy hxi' (hband j hj).2.2
    (hdrop.trans (by linarith))
  calc
    (j:ℝ) - i = ℓ * (((j:ℝ)/ℓ - v) - ((i:ℝ)/ℓ - v)) := by field_simp; ring
    _ ≤ ℓ * (4*C^3*d₀/K) := mul_le_mul_of_nonneg_left h hℓ.le
    _ = _ := by ring

/-- Apply the endpoint bound directly to the positive branch of the cubic. -/
theorem endpoint_count_of_saddle (t : ℝ) (hℓ : 0 < ℓ) (hu : 0 < u) (hK : 0 < K)
    (hd₀ : 0 < d₀) (hC : 1 ≤ C) (hω : |ω| ≤ C)
    (hband : ∀ i ∈ s, let d := (i:ℝ)/ℓ - v
                     0 < d ∧ d ≤ C*d₀ ∧ K/C ≤ kZero u d)
    (hz : ∀ i ∈ s, let d := (i:ℝ)/ℓ - v
                   z i ∈ Set.Icc (7/8) (9/8) ∧ (z i)^3 - (z i)^2 = -(ω*d^2/u)/2) :
    ((endpointHits s ℓ u v z t).card : ℝ) ≤ 1 + 4*C^3*(ℓ*d₀/K) := by
  apply endpoint_count t hℓ hu hK hd₀ hC hω hband
  intro i hi
  exact saddle_displacement hu (hband i hi).1 (hz i hi).1 (hz i hi).2

/- If one point belongs to J and the other does not, the latter supplies
a bound on the relevant side, even for an unbounded interval. -/
private theorem interval_boundary {J : Set ℝ} (hJ : J.OrdConnected) {a b : ℝ}
    (ha : a ∈ J) (hb : b ∉ J) :
    sInf J ∈ Set.uIcc a b ∨ sSup J ∈ Set.uIcc a b := by
  rcases le_total a b with hab | hba
  · have hu : b ∈ upperBounds J := fun _ hc =>
      le_of_not_gt fun h => hb (hJ.out ha hc ⟨hab,h.le⟩)
    exact Or.inr (Set.mem_uIcc_of_le (le_csSup ⟨b,hu⟩ ha) (csSup_le ⟨a,ha⟩ hu))
  · have hl : b ∈ lowerBounds J := fun _ hc =>
      le_of_not_gt fun h => hb (hJ.out hc ha ⟨h.le,hba⟩)
    exact Or.inl (Set.mem_uIcc_of_ge (le_csInf ⟨a,ha⟩ hl) (csInf_le ⟨b,hl⟩ ha))

private theorem interval_change {J : Set ℝ} (hJ : J.OrdConnected) {a b : ℝ}
    (h : ¬ (a ∈ J ↔ b ∈ J)) :
    sInf J ∈ Set.uIcc a b ∨ sSup J ∈ Set.uIcc a b := by
  by_cases ha : a ∈ J
  · exact interval_boundary hJ ha (fun hb => h (iff_of_true ha hb))
  · rw [Set.uIcc_comm]
    exact interval_boundary hJ (by by_contra hb; exact h (iff_of_false ha hb)) ha

/-- Changing an interval indicator costs at most two endpoint bounds.
This works with any choice of open or closed ends. -/
theorem interval_endpoint_count {J : Set ℝ} (hJ : J.OrdConnected)
    (hℓ : 0 < ℓ) (hu : 0 < u) (hK : 0 < K)
    (hd₀ : 0 < d₀) (hC : 1 ≤ C) (hω : |ω| ≤ C)
    (hband : ∀ i ∈ s, let d := (i:ℝ)/ℓ - v
                     0 < d ∧ d ≤ C*d₀ ∧ K/C ≤ kZero u d)
    (hmove : ∀ i ∈ s, let d := (i:ℝ)/ℓ - v
                     |kStar u d (z i) - kZero u d| ≤ 4*|ω|) :
    ((s.filter fun i : ℤ =>
      let d := (i:ℝ)/ℓ - v
      ¬ (kStar u d (z i) ∈ J ↔ kZero u d ∈ J)).card : ℝ) ≤
      2*(1 + 4*C^3*(ℓ*d₀/K)) := by
  let hits := endpointHits s ℓ u v z
  have bound (t : ℝ) : ((hits t).card : ℝ) ≤ 1 + 4*C^3*(ℓ*d₀/K) :=
    endpoint_count t hℓ hu hK hd₀ hC hω hband hmove
  calc
    _ ≤ ((hits (sInf J) ∪ hits (sSup J)).card : ℝ) := by
      apply Nat.cast_le.mpr
      apply card_le_card
      intro i hi
      obtain ⟨hi,hchange⟩ := mem_filter.mp hi
      apply mem_union.mpr
      exact (interval_change hJ hchange).imp (fun h => mem_filter.mpr ⟨hi,h⟩)
        (fun h => mem_filter.mpr ⟨hi,h⟩)
    _ ≤ ((hits (sInf J)).card : ℝ) + (hits (sSup J)).card := by
      exact_mod_cast card_union_le (hits (sInf J)) (hits (sSup J))
    _ ≤ _ := by rw [two_mul]; exact add_le_add (bound _) (bound _)

end GaussCircle.Arc
