module

public import GaussCircle.WhitneyGeometry

/-! Construct the dyadic caps and ν intervals of (37). The last index
is omitted, as in the proof on p. 20. Repetitions of an empty cap have
no effect on the square function. -/
set_option maxHeartbeats 1100000
@[expose] public noncomputable section
namespace GaussCircle.Sieve.Separation.Whitney
open Finset

variable {J : ℕ} {Δ K : ℝ}

def level (J : ℕ) (Δ : ℝ) := Nat.log 2 (min J ⌊1 / widthA Δ⌋₊)

theorem level_le (J : ℕ) (Δ : ℝ) : level J Δ ≤ Nat.log 2 J :=
  Nat.log_mono_right (min_le_left ..)

theorem coarse (jp : 0 < J) {d : ℕ} (hd : d ≤ level J Δ) : 1 ≤ (J:ℝ)*mesh d := by
  have b : (2:ℝ)^d ≤ J := by
    exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2) (hd.trans
      (level_le J Δ))).trans (Nat.pow_log_le_self 2 jp.ne')
  rw [mesh,← mul_div_assoc,one_le_div (by positivity),mul_one]
  exact b

theorem fine (h : Room J Δ K) (hA : 2 ≤ K*widthA Δ*J) :
    mesh (level J Δ) ≤ K*widthA Δ := by
  have hp := h.dp
  have ap : 0 < widthA Δ := by unfold widthA; positivity
  have kp : 2 ≤ K := by linarith only [h.size]
  have ka := mul_pos (zero_lt_two.trans_le kp) ap
  have c : (min J ⌊1/widthA Δ⌋₊) < 2^(level J Δ+1) :=
    Nat.lt_pow_succ_log_self (by decide : 1 < 2) _
  rw [mesh, div_le_iff₀ (by positivity)]
  rcases min_lt_iff.mp c with e | e
  · have e' : (J:ℝ) ≤ (2:ℝ)^(level J Δ+1) := by exact_mod_cast e.le
    rw [pow_succ] at e'
    linarith only [mul_le_mul_of_nonneg_left e' ka.le,hA]
  · have e' := (Nat.floor_lt (by positivity : 0 ≤ 1/widthA Δ)).mp e
    push_cast at e'
    rw [pow_succ,div_lt_iff₀ ap] at e'
    linarith only [e', mul_le_mul_of_nonneg_right kp
      (by positivity : 0 ≤ widthA Δ*(2:ℝ)^level J Δ)]

/-- Assigned by the half-open cell indices in the parent and the cap. -/
def cap (J a d j b : ℕ) : Finset (Fin J) :=
  univ.filter fun k => k.val+1 < J ∧ cell k d = j ∧ cell k a = b

def pieces (J a d j : ℕ) : Caps J := (range (2^a)).image (cap J a d j)

theorem pieces_disjoint (J a d j : ℕ) :
    (↑(pieces J a d j) : Set (Finset (Fin J))).PairwiseDisjoint id := by
  intro θ hθ φ hφ ne
  obtain ⟨b,_,rfl⟩ := mem_image.mp hθ
  obtain ⟨c,_,rfl⟩ := mem_image.mp hφ
  refine disjoint_left.mpr fun k hk hl => ne ?_
  have e := (mem_filter.mp hk).2.2.2.symm.trans (mem_filter.mp hl).2.2.2
  rw [show b = c by exact_mod_cast e]

theorem fits_cell {S : Finset (Fin J)} {s : ℝ} {d j : ℕ}
    (hc : ∀ k ∈ S, cell k d = j) (hs : mesh d ≤ s) : Fits S s := by
  refine ⟨j*mesh d,?_⟩
  intro k hk
  obtain ⟨a,b⟩ := location k d
  rw [hc k hk,Int.cast_natCast] at a b
  constructor <;> linarith only [a,b,mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α:=ℝ) J)]

theorem pieces_block (J a d j : ℕ) :
    Fits ((pieces J a d j).biUnion id) (mesh d) := by
  apply fits_cell (j:=j) _ le_rfl
  intro k hk
  obtain ⟨θ,ht,hm⟩ := mem_biUnion.mp hk
  obtain ⟨b,_,rfl⟩ := mem_image.mp ht
  exact (mem_filter.mp hm).2.2.1

theorem pieces_short (J a d j : ℕ) {s : ℝ} (h : mesh a ≤ s)
    (θ : Finset (Fin J)) (ht : θ ∈ pieces J a d j) : Fits θ s := by
  obtain ⟨b,_,rfl⟩ := mem_image.mp ht
  exact fits_cell (j:=b) (fun _ hk => (mem_filter.mp hk).2.2.2) h

theorem cell_mem {k : Fin J} (hk : k.val+1 < J) (n : ℕ) :
    ∃ j : ℕ, j < 2^n ∧ cell k n = j := by
  have jp : 0 < (J:ℝ) := Nat.cast_pos.mpr (by omega)
  have nn : 0 ≤ cell k n := Int.floor_nonneg.mpr (by positivity)
  have u : cell k n < (2:ℤ)^n := by
    rw [cell,Int.floor_lt,div_lt_iff₀ jp]
    push_cast
    rw [mul_comm ((k.val:ℝ)+1)]
    exact mul_lt_mul_of_pos_left (by exact_mod_cast hk) (by positivity)
  exact ⟨(cell k n).toNat,by exact_mod_cast (Int.toNat_lt nn).mpr u, (Int.toNat_of_nonneg nn).symm⟩

theorem assigned {k : Fin J} (hk : k.val+1 < J) (a d : ℕ) :
    ∃ j : Fin (2^d), ∃ θ ∈ pieces J a d j.val, k ∈ θ := by
  obtain ⟨j,hj,ej⟩ := cell_mem hk d
  obtain ⟨b,hb,eb⟩ := cell_mem hk a
  exact ⟨⟨j,hj⟩,cap J a d j b,mem_image.mpr ⟨b,mem_range.mpr hb,rfl⟩,
    mem_filter.mpr ⟨mem_univ _,hk,ej,eb⟩⟩

def grid (h : Room J Δ K) (hA : 2 ≤ K*widthA Δ*J) (d : Fin (level J Δ+1))
    (j : Fin (2^d.val)) : Geometry J Δ K (mesh d.val) where
  caps := pieces J (level J Δ) d.val j.val
  disjoint := pieces_disjoint ..
  block := pieces_block ..
  short := pieces_short _ _ _ _ (fine h hA)
  scale := coarse h.jp (Nat.le_of_lt_succ d.isLt)

end GaussCircle.Sieve.Separation.Whitney
