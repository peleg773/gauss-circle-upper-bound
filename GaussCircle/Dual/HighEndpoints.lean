module

public import GaussCircle.Dual.HighWindow

/-! Summing the endpoint errors in the Poisson transformation. -/
@[expose] public noncomputable section
namespace GaussCircle.Dual.Pair.High
open Real Finset

def endpoint (W x : ℝ) := if |x| ≤ 1 then W else 1/|x|

/-- Each unit distance band contains at most one integer on either side of y. -/
private theorem distance_card (s : Finset ℤ) (y : ℝ) (j : ℕ) :
    (s.filter fun n : ℤ => ⌊|y-n|⌋₊ = j).card ≤ 2 := by
  apply le_trans _ (card_le_two (a := ⌊y⌋-j) (b := ⌈y⌉+j))
  apply card_le_card
  intro n hn
  have h : ⌊|y-n|⌋ = (j:ℤ) := by
    rw [← Int.natCast_floor_eq_floor (abs_nonneg _), (mem_filter.mp hn).2]
  simp only [mem_insert, mem_singleton]
  rcases le_total (n:ℝ) y with l | r
  · rw [abs_of_nonneg (sub_nonneg.mpr l), Int.floor_sub_intCast] at h
    left
    omega
  · rw [abs_of_nonpos (sub_nonpos.mpr r), neg_sub, sub_eq_add_neg, add_comm,
      Int.floor_add_intCast, Int.floor_neg] at h
    right
    omega

theorem endpoint_sum {D W y : ℝ} (hd : 1 ≤ D) (hw : 1 ≤ W) (hy : 0 ≤ y) (hu : y ≤ D) :
    (∑ n ∈ Icc (-1 : ℤ) (⌈D⌉+1), endpoint W (y-n)) ≤ 100*(W+log (2+D)) := by
  let s := Icc (-1 : ℤ) (⌈D⌉+1)
  let near (n : ℤ) := |y-n| ≤ 1
  let t := s.filter fun n => ¬ near n
  have close : (∑ n ∈ s with near n, endpoint W (y-n)) ≤ 3*W := by
    have card : ((s.filter near).card : ℝ) ≤ 2+1 := by
      apply VanDerCorput.card_le_of_span (by norm_num)
      intro i hi j hj _
      linarith only [(abs_le.mp (mem_filter.mp hi).2).2, (abs_le.mp (mem_filter.mp hj).2).1]
    calc
      _ = ∑ _n ∈ s with near _n, W :=
        sum_congr rfl fun _ hn => ite_eq_left (mem_filter.mp hn).2
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by linarith only [card]) (by linarith only [hw])
  have maps : ∀ n ∈ t, ⌊|y-n|⌋₊ ∈ Icc 1 ⌊2+D⌋₊ := by
    intro n hn
    obtain ⟨hs, h⟩ := mem_filter.mp hn
    obtain ⟨l, u⟩ := mem_Icc.mp hs
    have l' : (-1:ℝ) ≤ n := by exact_mod_cast l
    have u' : (n:ℝ) ≤ (⌈D⌉:ℝ)+1 := by exact_mod_cast u
    refine mem_Icc.mpr ⟨Nat.le_floor ?_, Nat.floor_mono ?_⟩
    · rw [Nat.cast_one]
      exact (lt_of_not_ge h).le
    · apply abs_le.mpr
      constructor <;> linarith only [hy, hu, l', u', Int.ceil_lt_add_one D]
  have far : (∑ n ∈ t, endpoint W (y-n)) ≤ 2*(1+log (2+D)) := by
    have hh := harmonic_floor_le_one_add_log (2+D) (by linarith only [hd])
    rw [harmonic_eq_sum_Icc, Rat.cast_sum] at hh
    simp only [Rat.cast_inv, Rat.cast_natCast] at hh
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 2))
    rw [← sum_fiberwise_of_maps_to maps, mul_sum]
    refine sum_le_sum fun j hj => ?_
    calc
      _ ≤ ∑ _n ∈ t with ⌊|y-(_n:ℤ)|⌋₊ = j, (j:ℝ)⁻¹ := by
        refine sum_le_sum fun n hn => ?_
        obtain ⟨ht, eq⟩ := mem_filter.mp hn
        rw [endpoint, ite_eq_right (mem_filter.mp ht).2, ← one_div]
        apply one_div_le_one_div_of_le (Nat.cast_pos.mpr (mem_Icc.mp hj).1)
        rw [← eq]
        exact Nat.floor_le (abs_nonneg _)
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast distance_card t y j) (by positivity)
  rw [← sum_filter_add_sum_filter_not s near]
  exact (add_le_add close far).trans (by
    linarith only [hw, log_nonneg (show 1 ≤ 2+D by linarith only [hd])])

end GaussCircle.Dual.Pair.High
