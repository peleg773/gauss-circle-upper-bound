module

public import GaussCircle.Dual.EighthOrder
public import GaussCircle.Dual.EighthEnergy

/-! Exact reduction of the reciprocal eighth-root question to strictly
ordered quadruples. The repeated indices contribute O(N²) uniformly. -/
set_option maxHeartbeats 1600000
@[expose] public section
namespace GaussCircle.Dual.Pair.Eighth
open Finset

variable {N : ℕ}

private theorem pairs_le (N : ℕ) : (pairs N).card ≤ N^2 := by
  rw [pairs,interval,card_product,Nat.card_Ioc,sq]
  exact Nat.mul_le_mul (Nat.sub_le ..) (Nat.sub_le ..)

/-- A repeated middle index can be recovered with one outer endpoint
fixed, because the fourth label is then uniquely determined. -/
theorem repeated (hn : 8 ≤ N) :
    ((solutions N).filter fun w => w.2.1 = w.2.2).card ≤ N^2 := by
  refine (card_le_card_of_injOn (fun w : OrderedPair => (w.1.1,w.2.1)) ?_ ?_).trans (pairs_le N)
  · intro w hw
    have m := (mem_solution.mp (mem_filter.mp hw).1).1
    exact mem_product.mpr ⟨m.1.1,m.2.1⟩
  · rintro ⟨⟨a,b⟩,⟨c,d⟩⟩ h ⟨⟨e,f⟩,⟨k,l⟩⟩ h' he
    simp only [mem_coe,mem_filter,mem_solution] at h h'
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    obtain ⟨⟨m,q⟩,rfl⟩ := h
    obtain ⟨⟨m',q'⟩,rfl⟩ := h'
    have := (label_strict hn).injOn m.1.2 m'.1.2 (Nat.add_left_cancel (q.trans q'.symm))
    simp only [this]

theorem remove_repeats (hn : 8 ≤ N) :
    energy N ≤ 8*((distinct N).card + 2*N^2) := by
  let D := (pairs N).image fun p => (p,p)
  let R := (solutions N).filter fun w => w.2.1 = w.2.2
  have sub : ordered N ⊆ distinct N ∪ (D ∪ R) := by
    intro w hw
    obtain ⟨h,_,c,l⟩ := mem_filter.mp hw
    obtain ⟨⟨a,b⟩,q⟩ := mem_solution.mp h
    rw [mem_union,mem_union]
    rcases l.eq_or_lt with eq|lt
    · right; left
      rw [eq] at q
      have e : w.1 = w.2 := Prod.ext eq ((label_strict hn).injOn a.2 b.2 (Nat.add_left_cancel q))
      exact mem_image.mpr ⟨w.1,mem_product.mpr a,Prod.ext rfl e⟩
    rcases c.eq_or_lt with eq|lt'
    · exact Or.inr (Or.inr (mem_filter.mpr ⟨h,eq⟩))
    have r := label_strict hn a.1 b.1 lt
    left
    refine mem_filter.mpr ⟨h,lt,lt',?_⟩
    by_contra! bad
    have := (label_strict hn).antitoneOn a.2 b.2 bad
    omega
  apply (ordered_bound N).trans
  apply Nat.mul_le_mul_left
  apply (card_le_card sub).trans
  apply (card_union_le ..).trans
  rw [two_mul]
  exact Nat.add_le_add_left ((card_union_le ..).trans
    (Nat.add_le_add (card_image_le.trans (pairs_le _)) (repeated hn))) _

/-- The sole remaining estimate here involves i < j < k < l with the
two outer labels summing to the two inner labels. -/
def DistinctBound : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 8 ≤ N →
    ((distinct N).card:ℝ) ≤ C*(N:ℝ)^(2+ε)

theorem distinct_iff_energy : DistinctBound ↔ EnergyBound := by
  constructor
  · intro h ε ep
    obtain ⟨C,cp,u⟩ := h ε ep
    refine ⟨8*(C+8),by positivity,?_⟩
    intro N hn
    have n : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
    have pow : (N:ℝ)^2 ≤ (N:ℝ)^(2+ε) := by
      rw [← Real.rpow_two]
      exact Real.rpow_le_rpow_of_exponent_le n (by linarith)
    have p := Real.rpow_nonneg (Nat.cast_nonneg (α:=ℝ) N) (2+ε)
    by_cases big : 8 ≤ N
    · have b := Nat.cast_le (α:=ℝ) |>.mpr (remove_repeats big)
      push_cast at b
      linarith only [b,p,pow,u N big]
    · have small : energy N ≤ 64*N^2 := by
        apply (card_filter_le ..).trans
        rw [card_product]
        exact Nat.mul_le_mul ((pairs_le N).trans (by exact (Nat.pow_le_pow_left (show N ≤ 8 by omega) 2))) (pairs_le N)
      have b := Nat.cast_le (α:=ℝ) |>.mpr small
      push_cast at b
      linarith only [b,pow,mul_nonneg cp.le p]
  · intro h ε ep
    obtain ⟨C,cp,u⟩ := h ε ep
    refine ⟨C,cp,fun N hn => ?_⟩
    exact (Nat.cast_le.mpr (card_filter_le (solutions N) _)).trans (u N (by omega))

theorem spacing_iff_distinct : RobertSargos ↔ DistinctBound :=
  spacing_iff_energy.trans distinct_iff_energy.symm

end GaussCircle.Dual.Pair.Eighth
