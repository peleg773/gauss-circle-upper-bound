module

public import GaussCircle.Dual.EighthLabels

/-! Removing permutations from the additive energy. Three independent
swaps order the two pairs and place the smaller first index on the left. -/
set_option maxHeartbeats 1400000
@[expose] public section
namespace GaussCircle.Dual.Pair.Eighth
open Finset Real

def solutions (N : ℕ) := (pairs N ×ˢ pairs N).filter fun w => pairLabel N w.1 = pairLabel N w.2

def ordered (N : ℕ) := (solutions N).filter fun w =>
  w.1.1 ≤ w.1.2 ∧ w.2.1 ≤ w.2.2 ∧ w.1.1 ≤ w.2.1

def distinct (N : ℕ) := (solutions N).filter fun w =>
  w.1.1 < w.2.1 ∧ w.2.1 < w.2.2 ∧ w.2.2 < w.1.2

private theorem swap_bound {ι : Type*} (S : Finset ι)
    (P : ι → Prop) [DecidablePred P] (f : ι → ι)
    (inv : ∀ x, f (f x) = x) (h : ∀ x ∈ S, ¬ P x → f x ∈ S ∧ P (f x)) :
    S.card ≤ 2*(S.filter P).card := by
  rw [two_mul,← card_filter_add_card_filter_not P]
  refine Nat.add_le_add_left ?_ _
  apply card_le_card_of_injOn f
  · intro x hx
    exact mem_filter.mpr (h x (mem_filter.mp hx).1 (mem_filter.mp hx).2)
  · intro x _ y _ he
    simpa only [inv] using congrArg f he

theorem mem_solution {N : ℕ} {w : OrderedPair} :
    w ∈ solutions N ↔ ((w.1.1 ∈ interval N ∧ w.1.2 ∈ interval N) ∧
      (w.2.1 ∈ interval N ∧ w.2.2 ∈ interval N)) ∧
        label N w.1.1 + label N w.1.2 = label N w.2.1 + label N w.2.2 := by
  rw [solutions,mem_filter,pairs,mem_product,mem_product,mem_product]
  rfl

theorem ordered_bound (N : ℕ) : energy N ≤ 8*(ordered N).card := by
  let P (w : OrderedPair) := w.1.1 ≤ w.1.2
  let Q (w : OrderedPair) := w.2.1 ≤ w.2.2
  let R (w : OrderedPair) := w.1.1 ≤ w.2.1
  let S := solutions N
  have a := swap_bound S P (fun w => (w.1.swap,w.2)) (fun _ => rfl) (by
    rintro ⟨⟨u,v⟩,x⟩ h ne
    simp only [S,mem_solution,Prod.swap,P] at h ne ⊢
    exact ⟨⟨⟨⟨h.1.1.2,h.1.1.1⟩,h.1.2⟩,by rw [add_comm]; exact h.2⟩,le_of_not_ge ne⟩)
  have b := swap_bound (S.filter P) Q (fun w => (w.1,w.2.swap)) (fun _ => rfl) (by
    rintro ⟨x,⟨u,v⟩⟩ h ne
    simp only [S,mem_solution,mem_filter,Prod.swap,P,Q] at h ne ⊢
    exact ⟨⟨⟨⟨h.1.1.1,⟨h.1.1.2.2,h.1.1.2.1⟩⟩,by rw [add_comm (label N v)]; exact h.1.2⟩,
      h.2⟩,le_of_not_ge ne⟩)
  have c := swap_bound ((S.filter P).filter Q) R Prod.swap (fun _ => rfl) (by
    rintro ⟨x,y⟩ h ne
    simp only [S,solutions,mem_filter,mem_product,Prod.swap,P,Q,R] at h ne ⊢
    exact ⟨⟨⟨⟨⟨h.1.1.1.2,h.1.1.1.1⟩,h.1.1.2.symm⟩,h.2⟩,h.1.2⟩,le_of_not_ge ne⟩)
  have eq : (((S.filter P).filter Q).filter R) = ordered N := by
    ext
    simp only [S,P,Q,R,mem_filter,ordered,and_assoc]
  rw [eq] at c
  change S.card ≤ _
  omega

theorem label_strict {N : ℕ} (hn : 8 ≤ N) : StrictAntiOn (label N) (interval N : Set ℕ) := by
  let g (x : ℝ) := resolution N*x^(-(1/8):ℝ) + x
  have hn' : 8 ≤ (N:ℝ) := by exact_mod_cast hn
  have np : 0 < (N:ℝ) := by linarith
  have rn : 0 ≤ resolution N := by unfold resolution; positivity
  have jet {x : ℝ} (hx : x ∈ Set.Ioc (0:ℝ) N) :=
    ((Real.hasDerivAt_rpow_const (p:=-(1/8)) (Or.inl hx.1.ne')).const_mul
      (resolution N)).add (hasDerivAt_id' x)
  have anti : AntitoneOn g (Set.Ioc (0:ℝ) N) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioc ..)
      (fun x hx => (jet hx).continuousAt.continuousWithinAt)
      (fun x hx => (jet (interior_subset hx)).differentiableAt.differentiableWithinAt)
    intro x hx
    have h := interior_subset hx
    have comp := Real.rpow_le_rpow_of_nonpos h.1 h.2 (by norm_num : (-(1/8):ℝ)-1 ≤ 0)
    have eq : resolution N*(N:ℝ)^(-(1/8:ℝ)-1) = N := by
      unfold resolution
      rw [mul_assoc,← Real.rpow_add np,show (1/8:ℝ)+(-(1/8)-1) = -1 by ring,Real.rpow_neg_one]
      field_simp
    rw [(jet h).deriv]
    linarith only [eq,mul_le_mul_of_nonneg_left comp rn,hn']
  have mem {x : ℕ} (hx : x ∈ interval N) : (x:ℝ) ∈ Set.Ioc (0:ℝ) N := by
    have h := mem_Ioc.mp hx
    exact ⟨Nat.cast_pos.mpr (by omega),Nat.cast_le.mpr h.2⟩
  intro x hx y hy hxy
  have a := anti (mem hx) (mem hy) (Nat.cast_le.mpr hxy.le)
  have gap : (x:ℝ)+1 ≤ y := by exact_mod_cast hxy
  rw [floor_label N (Nat.cast_pos.mp (mem hy).1),floor_label N (Nat.cast_pos.mp (mem hx).1)]
  apply lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_floor _)
  push_cast
  unfold g at a
  unfold value
  linarith only [a,gap,Nat.floor_le (mul_nonneg rn
    (Real.rpow_nonneg (Nat.cast_nonneg (α:=ℝ) y) (-(1/8):ℝ)))]

end GaussCircle.Dual.Pair.Eighth
