module

public import GaussCircle.ArcRectangle

/-! Uniform subdivision of one closed interval. The rightmost cell
includes its upper endpoint. Each other boundary belongs to the cell
on its right. -/
set_option maxHeartbeats 800000
@[expose] public noncomputable section
namespace GaussCircle.Arc.Grid
open MeasureTheory Set

def step (a b : ℝ) (n : ℕ) := (b-a)/n

def left (a b : ℝ) {n : ℕ} (j : Fin n) := a + j.val*step a b n

def right (a b : ℝ) {n : ℕ} (j : Fin n) := left a b j + step a b n

def slot (a b : ℝ) {n : ℕ} (j : Fin n) :=
  if j.val+1 = n then Icc (left a b j) (right a b j)
  else Ico (left a b j) (right a b j)

variable {a b : ℝ} {n : ℕ}

theorem step_pos (hab : a < b) (hn : 0 < n) : 0 < step a b n :=
  div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr hn)

theorem mem_slot (x : ℝ) (j : Fin n) :
    x ∈ slot a b j ↔ left a b j ≤ x ∧ x ≤ right a b j ∧
      (x = right a b j → j.val+1=n) := by
  unfold slot
  split <;> simp only [mem_Icc,mem_Ico] <;> grind

theorem slot_ae (a b : ℝ) (j : Fin n) :
    slot a b j =ᵐ[volume] Icc (left a b j) (right a b j) := by
  unfold slot
  split
  · exact Filter.EventuallyEq.rfl
  · exact Ico_ae_eq_Icc

theorem finish (a b : ℝ) (hn : 0 < n) : a + n*step a b n = b := by
  rw [step,mul_div_cancel₀ _ (by positivity)]
  ring

theorem slot_subset (hab : a < b) (j : Fin n) : slot a b j ⊆ Icc a b := by
  intro x hx
  obtain ⟨hl,hu,_⟩ := (mem_slot x j).mp hx
  have hn : 0 < n := Nat.zero_lt_of_lt j.isLt
  have hp := step_pos hab hn
  have hj : (j.val:ℝ)+1 ≤ n := by exact_mod_cast j.isLt
  unfold right left at *
  exact ⟨(le_add_of_nonneg_right (by positivity)).trans hl,by
    linarith only [hu,finish a b hn,mul_le_mul_of_nonneg_right hj hp.le]⟩

theorem slot_cover (hab : a < b) (hn : 0 < n) {x : ℝ} (hx : x ∈ Icc a b) :
    ∃ j : Fin n, x ∈ slot a b j := by
  have hp := step_pos hab hn
  rcases hx.2.eq_or_lt with rfl | h
  · let j : Fin n := ⟨n-1, by omega⟩
    have hj : j.val+1 = n := by change n-1+1 = n; omega
    have hu : (j.val:ℝ)+1 = n := by exact_mod_cast hj
    have he : right a x j = x := by
      unfold right left
      have hf := finish a x hn
      rw [← hu] at hf
      linarith
    refine ⟨j,(mem_slot x j).mpr ⟨?_,he.ge,fun _ => hj⟩⟩
    unfold right at he
    linarith
  · let y := (x-a)/step a b n
    have hy : 0 ≤ y := div_nonneg (sub_nonneg.mpr hx.1) hp.le
    have hl : y < n := (div_lt_iff₀ hp).mpr (by linarith [finish a b hn])
    let j : Fin n := ⟨⌊y⌋₊,Nat.floor_lt hy |>.mpr hl⟩
    have h₁ := (le_div_iff₀ hp).mp (show (j.val:ℝ) ≤ y from Nat.floor_le hy)
    have h₂ := (div_lt_iff₀ hp).mp (show y < (j.val:ℝ)+1 from Nat.lt_floor_add_one y)
    have hu : x < right a b j := by unfold right left; linarith
    exact ⟨j,(mem_slot x j).mpr ⟨by unfold left; linarith,hu.le,fun he => (hu.ne he).elim⟩⟩

theorem slot_disjoint (hab : a < b) {i j : Fin n} (h : i ≠ j) :
    Disjoint (slot a b i) (slot a b j) := by
  have hp := step_pos hab (Nat.zero_lt_of_lt i.isLt)
  have sep {i j : Fin n} (lt : i < j) : Disjoint (slot a b i) (slot a b j) := by
    have hv : i.val < j.val := lt
    have he : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast hv
    have hr : right a b i ≤ left a b j := by
      unfold right left
      linarith only [mul_le_mul_of_nonneg_right he hp.le]
    apply disjoint_left.mpr
    intro x hi hj
    obtain ⟨_,hu,hh⟩ := (mem_slot x i).mp hi
    have hu' := hr.trans ((mem_slot x j).mp hj).1
    have := hh (le_antisymm hu hu')
    omega
  rcases lt_or_gt_of_ne h with h | h
  · exact sep h
  · exact (sep h).symm

end GaussCircle.Arc.Grid
