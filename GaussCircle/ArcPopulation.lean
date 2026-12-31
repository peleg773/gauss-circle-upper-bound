module

public import GaussCircle.ArcGrid
public import Mathlib.Analysis.Real.Pi.Bounds

/-! The four scaled lengths and the number of rectangular sampling cells.
Two points assigned to a cell pass all four spacing tests. -/
set_option maxHeartbeats 1100000
@[expose] public noncomputable section
namespace GaussCircle.Arc

def Close (K L : ℝ) (x y : Point) : Prop :=
  ∀ i, |x i-y i| * scale K L i ≤ 1

theorem same_cell {κ : Type*} {K L t W : ℝ} {C : Cells κ K t W}
    (hK : 0 < K) (hL : 0 < L) (hr : Rectangular C L)
    {j : κ} {x y : Point} (hx : x ∈ C.cell j) (hy : y ∈ C.cell j) : Close K L x y := by
  obtain ⟨a,b,sub,_,width⟩ := hr j
  intro i
  have pos : 0 < scale K L i := by fin_cases i <;> simp [scale] <;> positivity
  have h : |x i-y i| ≤ b i-a i := by
    have h₁ := (sub hx).1 i
    have h₂ := (sub hx).2 i
    have h₃ := (sub hy).1 i
    have h₄ := (sub hy).2 i
    rw [abs_le]
    constructor <;> linarith
  have hs := le_mul_of_one_le_left pos.le (by linarith [Real.pi_gt_three] : 1 ≤ 2*Real.pi)
  exact (mul_le_mul h hs pos.le (sub_pos.mpr (width i).1).le).trans (width i).2

namespace Grid

def lengths (K L t : ℝ) : Point := ![K*L,L,K*(L/t^2),L/t^2]

variable {K L t W B : ℝ}

theorem axis_bounds (hk : 0 < K) (hl : 0 < L) (ht : 0 < t) (hw : 2 ≤ W) (i : Fin 4) :
    lower K t W i < upper K t W i ∧
    (upper K t W i-lower K t W i)*(2*Real.pi*scale K L i) ≤ 16*W*lengths K L t i := by
  have h := height_pos hk ht
  have wp : 0 < W := by linarith
  have h₂ : height K t / W < W*height K t :=
    (div_le_self h.le (by linarith : 1 ≤ W)).trans_lt
      (lt_mul_of_one_lt_left h (by linarith))
  have hp : 0 < Real.pi := Real.pi_pos
  have aux : 2*Real.pi ≤ 16*W := by linarith [Real.pi_lt_four]
  have base : 2*W*height K t*(2*Real.pi) ≤ 16*W*height K t := by
    linarith only [mul_le_mul_of_nonneg_right Real.pi_lt_four.le (mul_pos wp h).le]
  fin_cases i <;> simp only [lower,upper,scale,lengths,Matrix.cons_val_zero,
    Fin.reduceFinMk,Fin.zero_eta]
  · norm_num
    nlinarith only [mul_le_mul_of_nonneg_right aux (mul_pos hk hl).le]
  · norm_num
    nlinarith only [mul_le_mul_of_nonneg_right aux hl.le]
  · refine ⟨h₂,?_⟩
    have hle : W*height K t - height K t/W ≤ 2*W*height K t := by
      linarith only [mul_pos wp h,div_pos h wp]
    rw [← mul_assoc]
    apply (mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right hle (by positivity : 0 ≤ 2*Real.pi)).trans base)
      (by positivity : 0 ≤ L*Real.sqrt K)).trans_eq
    unfold height
    rw [zpow_neg,zpow_ofNat]
    field_simp
    simp [Real.sq_sqrt hk.le]
    field_simp
  · change -(W*height K t) < W*height K t ∧
      (W*height K t - -(W*height K t))*(2*Real.pi*(L/Real.sqrt K)) ≤ 16*W*(L/t^2)
    refine ⟨by linarith only [mul_pos wp h],?_⟩
    rw [show W*height K t - -(W*height K t) = 2*W*height K t by ring,← mul_assoc]
    apply (mul_le_mul_of_nonneg_right base (by positivity : 0 ≤ L/Real.sqrt K)).trans_eq
    unfold height
    rw [zpow_neg,zpow_ofNat]
    field_simp

theorem exists_grid (hk : 0 < K) (hl : 0 < L) (ht : 0 < t) (hw : 2 ≤ W)
    (hb : 0 < B) (hmin : ∀ i, 1 ≤ B * lengths K L t i) :
    ∃ (P : ℕ) (C : Cells (Fin P) K t W), Rectangular C L ∧
      (P:ℝ) ≤ (16*W+B)^4*(K^2*L^4/t^4) := by
  let n := fun i => ⌈16*W*lengths K L t i⌉₊
  have wp : 0 < W := by linarith
  have pos (i) : 0 < lengths K L t i := pos_of_mul_pos_right
    (zero_lt_one.trans_le (hmin i)) hb.le
  have hn (i) : 0 < n i := Nat.ceil_pos.mpr (mul_pos (by positivity) (pos i))
  obtain ⟨C,hC⟩ := product_cells n hn (fun i => (axis_bounds hk hl ht hw i).1)
    (fun i => (axis_bounds hk hl ht hw i).2.trans (Nat.le_ceil _))
  refine ⟨_,C,hC,?_⟩
  have le (i) : (n i:ℝ) ≤ (16*W+B)*lengths K L t i := by
    have h := Nat.ceil_lt_add_one (mul_pos (by positivity : 0 < 16*W) (pos i)).le
    unfold n
    linarith only [h,hmin i]
  unfold Index
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin,Nat.cast_prod]
  apply (Finset.prod_le_prod₀ (fun i _ => Nat.cast_nonneg _) (fun i _ => le i)).trans_eq
  norm_num [Fin.prod_univ_succ,lengths]
  ring

end Grid
end GaussCircle.Arc
