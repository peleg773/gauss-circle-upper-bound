module

public import GaussCircle.Arc

/-! Rational replacement of the slope in the ordering on p. 24. -/
public section
namespace GaussCircle.Arc

/-- The mediant of the two enclosing crossings has the same comparisons
with each crossing `t` as `v` does. Both endpoints may coincide with `v`. -/
private theorem mediant_order {x y r s v t : ℝ} (hr : 0 < r) (hs : 0 < s)
    (lo : x/r ≤ v) (hi : v ≤ y/s)
    (left : t ≤ v → t ≤ x/r) (right : v ≤ t → y/s ≤ t) :
    (t ≤ v ↔ t*(r+s) ≤ x+y) ∧ (v ≤ t ↔ x+y ≤ t*(r+s)) := by
  rw [mul_add]
  constructor
  · constructor
    · intro h
      exact add_le_add ((le_div_iff₀ hr).mp (left h)) ((le_div_iff₀ hs).mp (h.trans hi))
    · contrapose!
      intro h
      exact add_lt_add_of_lt_of_le ((div_lt_iff₀ hr).mp (lo.trans_lt h))
        ((div_le_iff₀ hs).mp (right h.le))
  · constructor
    · intro h
      exact add_le_add ((div_le_iff₀ hr).mp (lo.trans h)) ((div_le_iff₀ hs).mp (right h))
    · contrapose!
      intro h
      exact add_lt_add_of_le_of_lt ((le_div_iff₀ hr).mp (left h.le))
        ((lt_div_iff₀ hs).mp (h.trans_le hi))

/-- For each denominator the floor and ceiling give the closest crossings
on either side. Take the mediant of the two extrema over all denominators. -/
private theorem rational_crossings (L : ℕ) (hL : 1 ≤ L) (v : ℝ) :
    ∃ a b : ℤ, 0 < b ∧ b ≤ 2*(L:ℤ) ∧ ∀ p q : ℤ, 0 < q → q ≤ (L:ℤ) →
      ((p:ℝ) ≤ v*q ↔ b*p ≤ a*q) ∧ (v*q ≤ (p:ℝ) ↔ a*q ≤ b*p) := by
  let D := Finset.Icc 1 (L:ℤ)
  have hD : D.Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by exact_mod_cast hL⟩⟩
  obtain ⟨r,hr,hmax⟩ := Finset.exists_max_image D (fun q => (⌊v*q⌋:ℝ)/q) hD
  obtain ⟨s,hs,hmin⟩ := Finset.exists_min_image D (fun q => (⌈v*q⌉:ℝ)/q) hD
  obtain ⟨hr₁,hr₂⟩ := Finset.mem_Icc.mp hr
  obtain ⟨hs₁,hs₂⟩ := Finset.mem_Icc.mp hs
  have rp : 0 < (r:ℝ) := by exact_mod_cast (show 0 < r by omega)
  have sp : 0 < (s:ℝ) := by exact_mod_cast (show 0 < s by omega)
  refine ⟨⌊v*r⌋ + ⌈v*s⌉, r+s, by omega, by omega, ?_⟩
  intro p q hq hqL
  have hmem : q ∈ D := Finset.mem_Icc.mpr ⟨by omega, hqL⟩
  have qp : 0 < (q:ℝ) := by exact_mod_cast hq
  have left (h : (p:ℝ)/q ≤ v) : (p:ℝ)/q ≤ (⌊v*r⌋:ℝ)/r := by
    apply le_trans _ (hmax q hmem)
    exact div_le_div_of_nonneg_right
      (Int.cast_le.mpr (Int.le_floor.mpr ((div_le_iff₀ qp).mp h))) qp.le
  have right (h : v ≤ (p:ℝ)/q) : (⌈v*s⌉:ℝ)/s ≤ (p:ℝ)/q := by
    apply le_trans (hmin q hmem)
    exact div_le_div_of_nonneg_right
      (Int.cast_le.mpr (Int.ceil_le.mpr ((le_div_iff₀ qp).mp h))) qp.le
  have h := mediant_order rp sp ((div_le_iff₀ rp).mpr (Int.floor_le (v*r)))
    ((le_div_iff₀ sp).mpr (Int.le_ceil (v*s))) left right
  simp only [div_mul_eq_mul_div, div_le_iff₀ qp, le_div_iff₀ qp,
    mul_comm (p:ℝ) ((r:ℝ)+s)] at h
  exact_mod_cast h

/-- A single rational slope preserves every weak order of the shifted
heights, including ties, for horizontal separations at most `L`. -/
theorem rational_order (L : ℕ) (hL : 1 ≤ L) (v : ℝ) (hv : 0 ≤ v) (hu : v ≤ 1) :
    ∃ a b : ℤ, 0 < b ∧ 0 ≤ a ∧ a ≤ b ∧ b ≤ 2*(L:ℤ) ∧ ∀ h l k m : ℤ,
      |l-m| ≤ (L:ℤ) → ((h:ℝ)-v*l ≤ (k:ℝ)-v*m ↔ b*h-a*l ≤ b*k-a*m) := by
  obtain ⟨a,b,hb,hbL,cross⟩ := rational_crossings L hL v
  have one : (1:ℤ) ≤ L := by exact_mod_cast hL
  have ha : 0 ≤ a := by simpa using (cross 0 1 one_pos one).1.mp (by simpa using hv)
  have hab : a ≤ b := by simpa using (cross 1 1 one_pos one).2.mp (by simpa using hu)
  refine ⟨a,b,hb,ha,hab,hbL,?_⟩
  intro h l k m hlm
  obtain ⟨h₁,h₂⟩ := abs_le.mp hlm
  rcases lt_trichotomy l m with lt | rfl | gt
  · simpa only [Int.cast_sub, mul_sub, sub_le_sub_iff, add_comm] using
      (cross (k-h) (m-l) (sub_pos.mpr lt) (by omega)).2
  · simp [mul_le_mul_iff_right₀ hb]
  · simpa only [Int.cast_sub, mul_sub, sub_le_sub_iff, add_comm] using
      (cross (h-k) (l-m) (sub_pos.mpr gt) h₂).1

end GaussCircle.Arc
