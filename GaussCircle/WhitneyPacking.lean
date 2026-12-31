module

public import GaussCircle.WhitneyRectangles

/-! The number of nonempty rectangles in a block is at most four
times the ratio s/r. Different caps cannot duplicate a cell. -/
set_option maxHeartbeats 1000000
@[expose] public noncomputable section
namespace GaussCircle.Sieve.Separation.Whitney
open Finset

variable {J a d j n : ℕ} {i : Fin (depth J)} {k l : Fin J} {θ : Finset (Fin J)}

theorem children (k : Fin J) (h : d ≤ n) :
    cell k d * 2^(n-d) ≤ cell k n ∧ cell k n < (cell k d + 1) * 2^(n-d) := by
  induction h with
  | refl => simp
  | @step m e ih =>
    rw [Nat.succ_sub e,pow_succ,← mul_assoc,← mul_assoc]
    rw [Nat.succ_eq_add_one]
    have := child k m
    omega

theorem finer (u : θ ∈ pieces J a d j) (hk : k ∈ θ) (hl : l ∈ θ)
    (h : tag k l = some i) : a < i.val ∧ d < i.val := by
  obtain ⟨b,_,rfl⟩ := mem_image.mp u
  obtain ⟨_,_,k₁,k₂⟩ := mem_filter.mp hk
  obtain ⟨_,_,l₁,l₂⟩ := mem_filter.mp hl
  have p := (tag_iff.mp h).1
  constructor
  · by_contra! le
    have q := apart_mono p le
    simp [apart,k₂,l₂] at q
  · by_contra! le
    have q := apart_mono p le
    simp [apart,k₁,l₁] at q

theorem unique_cap {φ : Finset (Fin J)} (u : θ ∈ pieces J a d j) (v : φ ∈ pieces J a d j)
    (hk : k ∈ θ) (hl : l ∈ φ) (h : cell k n = cell l n) (e : a ≤ n) : θ = φ := by
  obtain ⟨b,_,rfl⟩ := mem_image.mp u
  obtain ⟨c,_,rfl⟩ := mem_image.mp v
  have eq := same_ancestor h e
  rw [(mem_filter.mp hk).2.2.2,(mem_filter.mp hl).2.2.2] at eq
  rw [show b = c by exact_mod_cast eq]

theorem rect_injective :
    Set.InjOn (fun R : Rect J => R.2) ↑(rects (pieces J a d j) i) := by
  rintro ⟨θ,x⟩ hu ⟨φ,y⟩ hv (h : x = y)
  subst y
  obtain ⟨u,hx⟩ := mem_sigma.mp hu
  obtain ⟨v,hy⟩ := mem_sigma.mp hv
  obtain ⟨k,hk,l,hl,t,p,_⟩ := mem_keys.mp hx
  obtain ⟨m,hm,_,_,_,q,_⟩ := mem_keys.mp hy
  have eq : θ = φ := unique_cap u v hk hm (p.trans q.symm) (finer u hk hl t).1.le
  rw [eq]

theorem rect_count (J a d j : ℕ) (i : Fin (depth J)) :
    ((rects (pieces J a d j) i).card:ℝ) ≤ 4*(mesh d / mesh i.val) := by
  let S := rects (pieces J a d j) i
  rcases S.eq_empty_or_nonempty with h | h
  · change (S.card:ℝ) ≤ _
    rw [h,card_empty,Nat.cast_zero]
    exact mul_nonneg (by norm_num) (div_nonneg (mesh_pos _).le (mesh_pos _).le)
  have dn : d ≤ i.val := by
    obtain ⟨R,m⟩ := h
    obtain ⟨u,hx⟩ := mem_sigma.mp m
    obtain ⟨k,hk,l,hl,t,_,_⟩ := mem_keys.mp hx
    exact (finer u hk hl t).2.le
  let N := (2:ℤ)^(i.val-d)
  let A := Icc ((j:ℤ)*N) ((j+1:ℤ)*N-1)
  let B := ({-3,-2,2,3} : Finset ℤ)
  have inj : S.card ≤ (A ×ˢ B).card := by
    apply card_le_card_of_injOn (fun R : Rect J => (R.2.1,R.2.2-R.2.1))
    · intro R hR
      obtain ⟨u,hx⟩ := mem_sigma.mp hR
      obtain ⟨k,hk,l,hl,t,p,q⟩ := mem_keys.mp hx
      have loc := children k dn
      have jk : cell k d = j := by
        obtain ⟨b,_,e⟩ := mem_image.mp u
        rw [← e] at hk
        exact (mem_filter.mp hk).2.2.1
      rw [jk,p] at loc
      have near := partners t
      rw [p,q] at near
      simp only [mem_insert,mem_singleton] at near
      change (R.2.1,R.2.2-R.2.1) ∈ A ×ˢ B
      rw [mem_product]
      constructor
      · exact mem_Icc.mpr ⟨loc.1,Int.le_sub_one_of_lt loc.2⟩
      · simp only [B,mem_insert,mem_singleton]
        omega
    · intro R u Q v e
      apply rect_injective u v
      simp only [Prod.mk.injEq] at e
      change R.2 = Q.2
      exact Prod.ext e.1 (sub_left_inj.mp (e.2.trans (by rw [e.1])))
  have np : 0 ≤ N := by unfold N; positivity
  have count : A.card = 2^(i.val-d) := by
    rw [Int.card_Icc,show (j+1:ℤ)*N-1+1-j*N = N by ring]
    apply Nat.cast_injective (R := ℤ)
    rw [Int.toNat_of_nonneg np]
    push_cast
    rfl
  rw [card_product,count,show B.card = 4 by decide] at inj
  have le : (S.card:ℝ) ≤ (2:ℝ)^(i.val-d)*4 := by exact_mod_cast inj
  refine le.trans_eq ?_
  rw [mesh,mesh,pow_sub₀ _ (by norm_num) dn]
  field_simp

end GaussCircle.Sieve.Separation.Whitney
