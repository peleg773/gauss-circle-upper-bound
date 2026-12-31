/-
Adapted from Marcin Bartosiak's gauss-circle-23-74 (Apache-2.0).
Modified imports, namespaces and statements. See PROVENANCE.md.
-/
module

public import GaussCircle.Recovery.CommonPrime.Geometric
public import Mathlib.Tactic.Abel

set_option maxHeartbeats 1000000
@[expose] public noncomputable section
namespace GaussCircle.Dual
open Finset CommonPrime Real

theorem clipped_shift_error (f : ℕ → ℂ) (unit : ∀ n, ‖f n‖ ≤ 1) (a b s : ℕ) :
    ‖(∑ q ∈ Ico a b,f q)-(∑ q ∈ Ico a b,f (q+s))‖ ≤ 2*(s:ℝ) := by
  have tail (k : ℕ) : ‖∑ q ∈ Ico k (k+s),f q‖ ≤ (s:ℝ) := calc
    _ ≤ ∑ q ∈ Ico k (k+s),‖f q‖ := norm_sum_le ..
    _ ≤ ∑ _q ∈ Ico k (k+s),(1:ℝ) := sum_le_sum (fun q _ ↦ unit q)
    _ = _ := by simp
  by_cases order : a ≤ b
  · have eq : (∑ q ∈ Ico a b,f q)-(∑ q ∈ Ico a b,f (q+s)) =
        (∑ q ∈ Ico a (a+s),f q)-(∑ q ∈ Ico b (b+s),f q) := by
      rw [sum_Ico_add',sum_Ico_eq_sub f order,sum_Ico_eq_sub f (Nat.add_le_add_right order s),
        sum_Ico_eq_sub f (Nat.le_add_right ..),sum_Ico_eq_sub f (Nat.le_add_right ..)]
      abel
    rw [eq]; exact (norm_sub_le ..).trans (by linarith only [tail a,tail b])
  · rw [Ico_eq_empty_of_le (le_of_not_ge order)]
    simp

/-- Sum over every shift from one to J before taking norms. The error
    is at most 2HJ after division by J, even for empty clipped rows. -/
theorem mean_shift_error (H J : ℕ) (f : ℕ → ℕ → ℂ) (unit : ∀ h n, ‖f h n‖ ≤ 1)
    (a b : ℕ → ℕ) (c : ℕ → ℂ) (cu : ∀ h, ‖c h‖ ≤ 1) :
    let rows := Ico H (2*H)
    let base := ∑ h ∈ rows,c h*∑ q ∈ Ico (a h) (b h),f h q
    let shifted := ∑ h ∈ rows,c h*∑ q ∈ Ico (a h) (b h),∑ s ∈ range J,f h (q+(s+1))
    ‖(J:ℂ)*base-shifted‖ ≤ 2*(H:ℝ)*(J:ℝ)^2 := by
  intro rows base shifted
  let Δ := fun h s : ℕ ↦ (∑ q ∈ Ico (a h) (b h),f h q)-(∑ q ∈ Ico (a h) (b h),f h (q+(s+1)))
  have row (h : ℕ) : ‖c h*∑ s ∈ range J,Δ h s‖ ≤ (J:ℝ)*(2*J) := by
    have du (s : ℕ) (hs : s ∈ range J) : ‖Δ h s‖ ≤ 2*(J:ℝ) := by
      apply (clipped_shift_error (f h) (unit h) (a h) (b h) (s+1)).trans
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (mem_range.mp hs)) (by norm_num)
    calc _ = ‖c h‖*‖∑ s ∈ range J,Δ h s‖ := norm_mul ..
         _ ≤ ‖∑ s ∈ range J,Δ h s‖ := mul_le_of_le_one_left (norm_nonneg _) (cu h)
         _ ≤ ∑ s ∈ range J,‖Δ h s‖ := norm_sum_le ..
         _ ≤ ∑ _s ∈ range J,2*(J:ℝ) := sum_le_sum du
         _ = _ := by simp
  have split : (J:ℂ)*base-shifted=∑ h ∈ rows,c h*∑ s ∈ range J,Δ h s := by
    dsimp only [base,shifted,Δ]; rw [mul_sum,← sum_sub_distrib]; apply sum_congr rfl; intro h _
    rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,sum_comm (s:=range J)]
    ring
  rw [split]
  calc _ ≤ ∑ h ∈ rows,‖c h*∑ s ∈ range J,Δ h s‖ := norm_sum_le ..
       _ ≤ ∑ _h ∈ rows,(J:ℝ)*(2*J) := sum_le_sum (fun h _ ↦ row h)
       _ = _ := by simp [rows,show 2*H-H=H by omega]; ring

private theorem sum_prefix (w z : ℕ → ℂ) {J : ℕ} (jp : 1 ≤ J) :
    (∑ r ∈ Icc 1 J,w r*z r)=w J*(∑ r ∈ Icc 1 J,z r)-
      ∑ j ∈ Ico 1 J,(w (j+1)-w j)*(∑ r ∈ Icc 1 j,z r) := by
  induction J,jp using Nat.le_induction with
  | base => simp
  | succ J jp ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ J+1),sum_Ico_succ_top jp,ih,
      sum_Icc_succ_top (by omega : 1 ≤ J+1)]
    ring

/-- Sum a family of Taylor remainder weights by parts in the
    common shift coordinate, as required immediately before (3.12). -/
theorem mean_abel {ι : Type*} (I : Finset ι) {J : ℕ} (jp : 1 ≤ J) (z w : ι → ℕ → ℂ)
    {C B : ℝ} (cp : 0 < C) (bp : 0 ≤ B)
    (last : ∀ a ∈ I, ‖w a J‖ ≤ 1)
    (inc : ∀ a ∈ I, ∀ j ∈ Ico 1 J, ‖w a (j+1)-w a j‖ ≤ C/(J:ℝ))
    (prefixBound : ∀ j ∈ Icc 1 J, ∀ d : ι → ℂ, (∀ a ∈ I,‖d a‖ ≤ 1) →
      ‖∑ a ∈ I,d a*∑ r ∈ Icc 1 j,z a r‖ ≤ B) :
    ‖∑ a ∈ I,∑ r ∈ Icc 1 J,w a r*z a r‖ ≤ (1+C)*B := by
  let F := fun a j ↦ ∑ r ∈ Icc 1 j,z a r
  have jpos : 0 < (J:ℝ) := by exact_mod_cast (show 0 < J by omega)
  let s := C/(J:ℝ)
  have sp : 0 < s := div_pos cp jpos
  have weighted (j) (hj : j ∈ Ico 1 J) :
      ‖∑ a ∈ I,(w a (j+1)-w a j)*F a j‖ ≤ s*B := by
    let d := fun a ↦ (w a (j+1)-w a j)/(s:ℂ)
    have du (a) (ha : a ∈ I) : ‖d a‖ ≤ 1 := by
      dsimp only [d]; rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos sp,div_le_one sp]
      exact inc a ha j hj
    have eq : (∑ a ∈ I,(w a (j+1)-w a j)*F a j)=(s:ℂ)*∑ a ∈ I,d a*F a j := by
      rw [mul_sum]; apply sum_congr rfl; intro a _
      dsimp only [d]; field_simp [show (s:ℂ) ≠ 0 by exact_mod_cast sp.ne']
    rw [eq,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos sp]
    exact mul_le_mul_of_nonneg_left (prefixBound j (Ico_subset_Icc_self hj) d du) sp.le
  have eq : (∑ a ∈ I,∑ r ∈ Icc 1 J,w a r*z a r)=
      (∑ a ∈ I,w a J*F a J)-∑ j ∈ Ico 1 J,∑ a ∈ I,(w a (j+1)-w a j)*F a j := by
    simp_rw [sum_prefix _ _ jp]; rw [sum_sub_distrib,sum_comm (s:=I) (t:=Ico 1 J)]
  have bound : ‖∑ j ∈ Ico 1 J,∑ a ∈ I,(w a (j+1)-w a j)*F a j‖ ≤ C*B := calc
    _ ≤ ∑ j ∈ Ico 1 J, ‖∑ a ∈ I,(w a (j+1)-w a j)*F a j‖ := norm_sum_le ..
    _ ≤ ∑ _j ∈ Ico 1 J,s*B := sum_le_sum weighted
    _ ≤ (J:ℝ)*(s*B) := by
      rw [sum_const,nsmul_eq_mul,Nat.card_Ico]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le ..)) (mul_nonneg sp.le bp)
    _ = _ := by dsimp [s]; field_simp
  rw [eq]
  apply (norm_sub_le ..).trans
  linarith only [bound,prefixBound J (mem_Icc.mpr ⟨jp,le_rfl⟩) (fun a ↦ w a J) last]

theorem positive_shift_range (J : ℕ) (f : ℕ → ℂ) :
    (∑ r ∈ range J,f (r+1))=∑ r ∈ Icc 1 J,f r := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [sum_range_succ,ih,sum_Icc_succ_top (show 1 ≤ J+1 by omega)]

end GaussCircle.Dual
