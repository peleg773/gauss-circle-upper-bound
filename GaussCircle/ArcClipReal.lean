module

public import GaussCircle.ArcRowPrefix

/-! The real row associated to the three cuts. Reference frequencies
are selected by testing k₀ on this row, with no integer rounding. -/
set_option maxHeartbeats 1000000
@[expose] public noncomputable section
namespace GaussCircle.Arc.Third
open Real Finset
open scoped Classical

def realRow (K L C : ℝ) (J : Cuts) (r : ℤ × ℤ) : Set ℝ :=
  {k | ((K/C ≤ k ∧ k ≤ C*K) ∧ (L/C ≤ (r.2:ℝ) ∧ (r.2:ℝ) ≤ C*L)) ∧
    k ∈ J.1.val ∧ (r.2:ℝ) ∈ J.2.1.val ∧ (r.2:ℝ)/√k ∈ J.2.2.val ∧ ⌊k/(K/C)⌋ = r.1}

def flat (ℓ u v x : ℝ) := ℓ*(√u/√x+v)

def reference (K L C : ℝ) (J : Cuts) (r : ℤ × ℤ) (u v : ℝ) : Finset ℤ :=
  (Icc ⌈(r.2:ℝ)*v⌉ ⌊flat r.2 u v (K/C)⌋).filter fun q : ℤ =>
    0 < (q:ℝ)/r.2-v ∧ kZero u ((q:ℝ)/r.2-v) ∈ realRow K L C J r

variable {K L C u v : ℝ} {J : Cuts} {r : ℤ × ℤ} {q : ℤ}

theorem real_lattice (i : ℤ) : i ∈ rowSet K L C J r ↔ (i:ℝ) ∈ realRow K L C J r := by
  rw [mem_row,mem_support]
  change ((_ ∧ _ ∧ _ ∧ _) ∧ _) ↔ _ ∧ _ ∧ _ ∧ _ ∧ _
  tauto

theorem real_connected (kp : 0 < K) (lp : 0 < L) (cp : 0 < C) :
    (realRow K L C J r).OrdConnected := by
  constructor
  intro i hi k hk j hj
  obtain ⟨ij,jk⟩ := hj
  obtain ⟨⟨⟨lo,_⟩,hl⟩,hi',hy,hu,ei⟩ := hi
  obtain ⟨⟨⟨_,up⟩,_⟩,hk',_,hv,ek⟩ := hk
  have ip := (div_pos kp cp).trans_le lo
  have rp := (div_pos lp cp).trans_le hl.1
  have mp {p q : ℝ} (hp : 0 < p) (h : p ≤ q) : (r.2:ℝ)/√q ≤ (r.2:ℝ)/√p :=
    div_le_div_of_nonneg_left rp.le (by positivity) (sqrt_le_sqrt h)
  refine ⟨⟨⟨lo.trans ij,jk.trans up⟩,hl⟩,J.1.property.out hi' hk' ⟨ij,jk⟩,hy,
    J.2.2.property.out hv hu ⟨mp (ip.trans_le ij) jk,mp ip ij⟩,?_⟩
  exact le_antisymm ((Int.floor_mono (div_le_div_of_nonneg_right jk (by positivity :
    0 ≤ K/C))).trans_eq ek) (ei ▸ Int.floor_mono (div_le_div_of_nonneg_right ij (by positivity : 0 ≤ K/C)))

theorem flat_iff {x ℓ h : ℝ} (up : 0 < u) (xp : 0 < x) (hp : 0 < ℓ) :
    flat ℓ u v x = h ↔ 0 < h/ℓ-v ∧ kZero u (h/ℓ-v) = x := by
  constructor
  · rintro rfl
    rw [flat,mul_div_cancel_left₀ _ hp.ne',add_sub_cancel_right]
    refine ⟨by positivity,?_⟩
    rw [kZero,div_pow,sq_sqrt up.le,sq_sqrt xp.le]
    field_simp
  · rintro ⟨dp,e⟩
    rw [← e,flat,kZero,sqrt_div up.le,sqrt_sq dp.le]
    field_simp
    ring

theorem reference_image (kp : 0 < K) (lp : 0 < L) (cp : 0 < C) (up : 0 < u) (q : ℤ) :
    q ∈ reference K L C J r u v ↔ ∃ x ∈ realRow K L C J r, flat r.2 u v x = q := by
  rw [reference,mem_filter,mem_Icc,Int.ceil_le,Int.le_floor]
  constructor
  · rintro ⟨_,dp,hx⟩
    exact ⟨_,hx,(flat_iff up ((div_pos kp cp).trans_le hx.1.1.1)
      ((div_pos lp cp).trans_le hx.1.2.1)).mpr ⟨dp,rfl⟩⟩
  · rintro ⟨x,hx,e⟩
    have lo := hx.1.1.1
    have hp := (div_pos lp cp).trans_le hx.1.2.1
    obtain ⟨dp,eq⟩ := (flat_iff up ((div_pos kp cp).trans_le lo) hp).mp e
    refine ⟨⟨?_,?_⟩,dp,eq.symm ▸ hx⟩
    · rw [← e,flat]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) hp.le
    · rw [← e,flat,flat]
      exact mul_le_mul_of_nonneg_left (add_le_add_left
        (div_le_div_of_nonneg_left (sqrt_nonneg _) (by positivity) (sqrt_le_sqrt lo)) _) hp.le

end GaussCircle.Arc.Third
