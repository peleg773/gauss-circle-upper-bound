module

public import GaussCircle.Dual.SievePerturbation

/-! Choose a Fourier grid whose mesh on either axis is at most 1/X.
The grid has order O(X) for fixed coordinate bounds. No periodic
identifications occur among distinct rounded coordinates. -/
set_option maxHeartbeats 1200000
@[expose] public noncomputable section
namespace GaussCircle.Dual.Pair
open Real Finset

variable {α β : Type*} {S : Finset α} {I : Finset β}
  {D E X A B W : ℝ} {m : ℕ}

structure Mesh (X D E A B : ℝ) (m : ℕ) : Prop where
  xpos : 1 ≤ X
  mp : 0 < m
  size : (m:ℝ) ≤ (16*(D+1)*(E+1)+1)*X
  scale : A*B = X*m
  fineA : X ≤ A
  fineB : X ≤ B
  rangeA : (A*D+1)*2 < m
  rangeB : (B*E+1)*2 < m

theorem exists_mesh (dx : 0 < D) (ey : 0 < E) (hx : 1 ≤ X) :
    ∃ (m : ℕ) (A B : ℝ), Mesh X D E A B m := by
  let m := ⌈16*(D+1)*(E+1)*X⌉₊
  let A := 4*(E+1)*X
  let B := (m:ℝ)/(4*(E+1))
  have xp := zero_lt_one.trans_le hx
  have ml : 16*(D+1)*(E+1)*X ≤ (m:ℝ) := Nat.le_ceil _
  have aux : 4*(E+1)*X < (m:ℝ) := by
    apply lt_of_lt_of_le _ ml
    nlinarith only [mul_pos (mul_pos dx (show 0 < E+1 by positivity)) xp,
      mul_pos (show 0 < E+1 by positivity) xp]
  have mp : 0 < (m:ℝ) := lt_of_lt_of_le (by positivity) ml
  refine ⟨m,A,B,hx,Nat.cast_pos.mp mp,?_,?_,?_,?_,?_,?_⟩
  · have hi := Nat.ceil_lt_add_one (by positivity : 0 ≤ 16*(D+1)*(E+1)*X)
    unfold m
    linarith
  · unfold A B
    field_simp
  · unfold A
    nlinarith only [xp,mul_pos ey xp]
  · unfold B
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact aux.le
  · unfold A
    nlinarith only [ml,hx,mul_pos ey xp,mul_pos (mul_pos dx (show 0 < E+1 by positivity)) xp]
  · have hl : 4 < (m:ℝ) := by nlinarith only [aux,hx,mul_pos ey xp]
    have u : B*E ≤ m/4 := by
      unfold B
      rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith only [mp]
    linarith

def collisionCount (S : Finset α) (x : α → ℝ) (X : ℝ) :=
  ((S ×ˢ S).filter fun p => |x p.1 - x p.2| ≤ 1/X).card

theorem mesh_collisions (S : Finset α) (x : α → ℝ) (xp : 0 < X) (fine : X ≤ A) :
    ((S ×ˢ S).filter fun p => ⌊A*x p.1⌋ = ⌊A*x p.2⌋).card ≤ collisionCount S x X := by
  refine card_le_card fun p h => mem_filter.mpr ⟨(mem_filter.mp h).1,?_⟩
  have e := (mem_filter.mp h).2
  have u := Int.lt_floor_add_one (A*x p.1)
  have l := Int.floor_le (A*x p.1)
  rw [e] at u l
  apply le_trans _ (one_div_le_one_div_of_le xp fine)
  rw [abs_le,neg_div',div_le_iff₀ (xp.trans_le fine),le_div_iff₀ (xp.trans_le fine)]
  constructor <;> linarith only [u,l,Int.lt_floor_add_one (A*x p.2),Int.floor_le (A*x p.2)]

theorem mesh_range (x : α → ℝ) (ap : 0 < A) (range : (A*D+1)*2 < m)
    (hx : ∀ i ∈ S, |x i| ≤ D) (i : α) (hi : i ∈ S) : |⌊A*x i⌋| * 2 < (m:ℤ) := by
  have b : |A*x i| ≤ A*D := by
    rw [abs_mul,abs_of_pos ap]
    exact mul_le_mul_of_nonneg_left (hx i hi) ap.le
  have u : |(⌊A*x i⌋:ℝ)| ≤ A*D+1 := by
    rw [abs_le]
    constructor <;> linarith only [(abs_le.mp b).1,(abs_le.mp b).2,
      Int.lt_floor_add_one (A*x i),Int.floor_le (A*x i)]
  exact_mod_cast (show |(⌊A*x i⌋:ℝ)| * 2 < (m:ℝ) by linarith)

theorem Mesh.transfer (s : Mesh X D E A B m) (x : α → ℝ) (y : β → ℝ)
    (hx : ∀ i ∈ S, |x i| ≤ D) (hy : ∀ j ∈ I, |y j| ≤ E)
    (bound : BilinearEstimate S I (fun i j => (⌊A*x i⌋:ℝ)*⌊B*y j⌋/m) W) :
    BilinearEstimate S I (fun i j => X*x i*y j) (Real.exp (2*π)*(Real.exp (2*π)*W)) := by
  have xp := zero_lt_one.trans_le s.xpos
  have ap := xp.trans_le s.fineA
  have bp := xp.trans_le s.fineB
  have mp : 0 < (m:ℝ) := Nat.cast_pos.mpr s.mp
  have frac (u : ℝ) : |u-⌊u⌋| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
    linarith only [Int.lt_floor_add_one u]
  have first := bound.perturb (fun i => x i*A-⌊A*x i⌋) (fun j => B*y j/m)
    (fun i _ => by rw [mul_comm]; exact frac _) (by
      intro j hj
      rw [abs_div,abs_of_pos mp,abs_mul,abs_of_pos bp,div_le_one mp]
      exact (mul_le_mul_of_nonneg_left (hy j hj) bp.le).trans (by linarith only [s.rangeB,mp]))
  have last := first.perturb (fun i => (⌊A*x i⌋:ℝ)/m) (fun j => B*y j-⌊B*y j⌋)
    (by
      intro i hi
      rw [abs_div,abs_of_pos mp,div_le_one mp]
      have u : |(⌊A*x i⌋:ℝ)| * 2 < (m:ℝ) := by exact_mod_cast mesh_range x ap s.rangeA hx i hi
      linarith) (fun j _ => frac _)
  have id : (fun i j => X*x i*y j) = (fun i j =>
      (⌊A*x i⌋:ℝ)*⌊B*y j⌋/m + (x i*A-⌊A*x i⌋)*(B*y j/m) +
      ((⌊A*x i⌋:ℝ)/m)*(B*y j-⌊B*y j⌋)) := by
    funext i j
    field_simp
    linear_combination -x i*y j*s.scale
  rw [id]
  exact last

end GaussCircle.Dual.Pair
