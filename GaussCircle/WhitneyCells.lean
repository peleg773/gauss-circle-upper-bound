module

public import GaussCircle.SeparationWhitney
public import Mathlib.Data.Nat.Log

/-! The Whitney decomposition in §6, p. 21. A grid point at a dyadic
boundary is in the cell to the right. The first scale at which two
cells cease to be neighbors is selected, in either orientation. -/
set_option maxHeartbeats 1000000
@[expose] public noncomputable section
namespace GaussCircle.Sieve.Separation.Whitney
open Finset

variable {J n : ℕ} {k l : Fin J}

def depth (J : ℕ) := Nat.log 2 J + 3

def mesh (n : ℕ) : ℝ := 1/(2:ℝ)^n

def cell (k : Fin J) (n : ℕ) : ℤ := ⌊((k.val:ℝ)+1)*2^n/J⌋

def apart (k l : Fin J) (n : ℕ) := 1 < |cell k n - cell l n|

instance (k l : Fin J) (n : ℕ) : Decidable (apart k l n) := by unfold apart; infer_instance

theorem mesh_pos (n : ℕ) : 0 < mesh n := by unfold mesh; positivity

theorem location (k : Fin J) (n : ℕ) :
    (cell k n:ℝ)*(J*mesh n) ≤ (k.val:ℝ)+1 ∧
    (k.val:ℝ)+1 < ((cell k n:ℝ)+1)*(J*mesh n) := by
  have jp : 0 < (J:ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt k.isLt)
  have eq : (((k.val:ℝ)+1)*2^n/J)*(J*mesh n) = (k.val:ℝ)+1 := by
    unfold mesh
    field_simp
  have p := mul_pos jp (mesh_pos n)
  exact ⟨(mul_le_mul_of_nonneg_right (Int.floor_le _) p.le).trans_eq eq,
    eq.symm.trans_lt (mul_lt_mul_of_pos_right (Int.lt_floor_add_one _) p)⟩

theorem near (h : ¬ apart k l n) :
    |(k.val:ℝ)-l.val| < 2*J*mesh n := by
  have d : |(cell k n:ℝ)-cell l n| ≤ 1 := by
    exact_mod_cast (le_of_not_gt h : |cell k n-cell l n| ≤ 1)
  have p := mul_pos (Nat.cast_pos.mpr (Nat.zero_lt_of_lt k.isLt) : (0:ℝ) < J) (mesh_pos n)
  obtain ⟨a,b⟩ := location k n
  obtain ⟨c,d'⟩ := location l n
  obtain ⟨x,y⟩ := abs_le.mp d
  rw [abs_lt]
  constructor <;> linarith only [a,b,c,d',mul_le_mul_of_nonneg_right x p.le,
    mul_le_mul_of_nonneg_right y p.le]

theorem far (h : apart k l n) : J*mesh n < |(k.val:ℝ)-l.val| := by
  have d : 2 ≤ |(cell k n:ℝ)-cell l n| := by
    unfold apart at h
    exact_mod_cast (show 2 ≤ |cell k n-cell l n| by omega)
  have p := mul_pos (Nat.cast_pos.mpr (Nat.zero_lt_of_lt k.isLt) : (0:ℝ) < J) (mesh_pos n)
  obtain ⟨a,b⟩ := location k n
  obtain ⟨c,d'⟩ := location l n
  rcases le_total 0 ((cell k n:ℝ)-cell l n) with e | e
  · rw [abs_of_nonneg e] at d
    exact lt_of_lt_of_le (by linarith only [a,d',mul_le_mul_of_nonneg_right d p.le]) (le_abs_self _)
  · rw [abs_of_nonpos e] at d
    exact lt_of_lt_of_le (by linarith only [b,c,mul_le_mul_of_nonneg_right d p.le]) (neg_le_abs _)

theorem first_near (k l : Fin J) : ¬ apart k l 0 := by
  intro h
  have d := far h
  norm_num [mesh] at d
  have a : (k.val:ℝ) < J := by exact_mod_cast k.isLt
  have b : (l.val:ℝ) < J := by exact_mod_cast l.isLt
  exact (not_le_of_gt d) (abs_le.mpr (by constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) k.val,Nat.cast_nonneg (α:=ℝ) l.val]))

theorem last_apart (h : k ≠ l) : apart k l (Nat.log 2 J+2) := by
  by_contra hh
  have a := near hh
  have u : (J:ℝ) < 2^(Nat.log 2 J+1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) J
  have b : 2*(J:ℝ)*mesh (Nat.log 2 J+2) < 1 := by
    unfold mesh
    rw [← mul_div_assoc,div_lt_iff₀ (by positivity),pow_succ]
    linarith
  have t : |(k.val:ℝ)-l.val| < 1 := a.trans b
  have : |(k.val:ℤ)-l.val| < 1 := by exact_mod_cast t
  rw [abs_lt] at this
  omega

def first (h : k ≠ l) := Nat.find (show ∃ n, apart k l n from ⟨_,last_apart h⟩)

theorem first_spec (h : k ≠ l) : apart k l (first h) :=
  Nat.find_spec (show ∃ n, apart k l n from ⟨_,last_apart h⟩)

theorem first_lt (h : k ≠ l) : first h < depth J :=
  Nat.lt_succ_of_le (Nat.find_min' (show ∃ n, apart k l n from ⟨_,last_apart h⟩) (last_apart h))

theorem first_pos (h : k ≠ l) : 0 < first h := by
  by_contra! t
  have a := first_spec h
  rw [Nat.eq_zero_of_le_zero t] at a
  exact first_near k l a

theorem parents (h : k ≠ l) : ¬ apart k l (first h-1) :=
  Nat.find_min (show ∃ n, apart k l n from ⟨_,last_apart h⟩)
    (show first h-1 < first h from Nat.sub_lt (first_pos h) (by decide))

theorem first_distance (h : k ≠ l) :
    J*mesh (first h) < |(k.val:ℝ)-l.val| ∧
      |(k.val:ℝ)-l.val| ≤ 4*J*mesh (first h) := by
  have a := near (parents h)
  have eq : mesh (first h - 1) = 2*mesh (first h) := by
    unfold mesh
    conv_rhs => rw [← Nat.sub_add_cancel (first_pos h),pow_succ]
    field_simp
  rw [eq] at a
  exact ⟨far (first_spec h),by linarith⟩

end GaussCircle.Sieve.Separation.Whitney
