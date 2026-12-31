module

public import GaussCircle.WhitneyCells

/-! Exact classification by nonadjacent children of adjacent parents.
This is the ordered partition on page 21, with at most four possible
partner cells at a fixed scale. -/
set_option maxHeartbeats 1000000
@[expose] public noncomputable section
namespace GaussCircle.Sieve.Separation.Whitney

variable {J n : ℕ} {k l : Fin J}

theorem child (k : Fin J) (n : ℕ) :
    2*cell k n ≤ cell k (n+1) ∧ cell k (n+1) ≤ 2*cell k n+1 := by
  let x := ((k.val:ℝ)+1)*2^n/J
  have e : cell k (n+1) = ⌊2*x⌋ := by
    unfold cell x
    rw [pow_succ]
    congr 1
    ring
  rw [e]
  change 2*⌊x⌋ ≤ ⌊2*x⌋ ∧ ⌊2*x⌋ ≤ 2*⌊x⌋+1
  constructor
  · rw [Int.le_floor]
    push_cast
    linarith only [Int.floor_le x]
  · apply Int.le_of_lt_add_one
    rw [Int.floor_lt]
    push_cast
    linarith only [Int.lt_floor_add_one x]

theorem apart_next (h : apart k l n) : apart k l (n+1) := by
  have u := child k n
  have v := child l n
  unfold apart at *
  rw [lt_abs] at h ⊢
  omega

theorem apart_mono {m : ℕ} (h : apart k l n) (e : n ≤ m) : apart k l m := by
  induction e with
  | refl => exact h
  | step _ ih => exact apart_next ih

theorem parents_adjacent (h : k ≠ l) : |cell k (first h-1)-cell l (first h-1)| = 1 := by
  have a := first_spec h
  have b := parents h
  have c := child k (first h - 1)
  have d := child l (first h - 1)
  rw [Nat.sub_add_cancel (first_pos h)] at c d
  unfold apart at *
  rw [lt_abs] at a
  rw [not_lt,abs_le] at b
  rw [abs_eq (by decide)]
  omega

def tag (k l : Fin J) : Option (Fin (depth J)) :=
  if h : k = l then none else some ⟨first h, first_lt h⟩

theorem diagonal (k l : Fin J) : tag k l = none ↔ k = l := by
  unfold tag
  split <;> simp_all

theorem tag_iff {i : Fin (depth J)} :
    tag k l = some i ↔ apart k l i.val ∧ ¬ apart k l (i.val-1) := by
  by_cases h : k = l
  · subst l
    simp [tag,apart]
  rw [tag,dite_eq_right h,Option.some.injEq]
  constructor
  · rintro rfl
    exact ⟨first_spec h,parents h⟩
  · rintro ⟨a,b⟩
    apply Fin.ext
    change first h = i.val
    have m : first h ≤ i.val :=
      Nat.find_min' (show ∃ n, apart k l n from ⟨_,last_apart h⟩) a
    exact le_antisymm m (le_of_not_gt (fun e => b (apart_mono (first_spec h) (by omega))))

theorem partners {i : Fin (depth J)} (h : tag k l = some i) :
    cell l i.val ∈ ({cell k i.val-3, cell k i.val-2,
      cell k i.val+2, cell k i.val+3} : Finset ℤ) := by
  obtain ⟨a,b⟩ := tag_iff.mp h
  have u : 0 < i.val := by
    by_contra! f
    rw [Nat.eq_zero_of_le_zero f] at a
    exact first_near k l a
  have c := child k (i.val-1)
  have d := child l (i.val-1)
  rw [Nat.sub_add_cancel u] at c d
  unfold apart at a b
  rw [lt_abs] at a
  rw [not_lt,abs_le] at b
  simp only [Finset.mem_insert,Finset.mem_singleton]
  omega

theorem tag_span {i : Fin (depth J)} (h : tag k l = some i) :
    k ≠ l ∧ J*mesh i.val < |(k.val:ℝ)-l.val| ∧ |(k.val:ℝ)-l.val| ≤ 4*J*mesh i.val := by
  by_cases e : k = l
  · rw [(diagonal k l).mpr e] at h
    contradiction
  rw [tag,dite_eq_right e,Option.some.injEq] at h
  subst i
  exact ⟨e,first_distance e⟩

end GaussCircle.Sieve.Separation.Whitney
