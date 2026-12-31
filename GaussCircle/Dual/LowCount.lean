module

public import GaussCircle.Dual.LowScales
public import GaussCircle.Dual.LowGap
public import GaussCircle.Dual.LowFold
public import Mathlib.Data.Nat.ModEq

/-! Counting sites after the fifth coordinate has been folded.
Two neighbors of the same site with the same row and label are
determined by the residue of the denominator modulo 10⁷J+1. -/
set_option maxHeartbeats 1200000
@[expose] public noncomputable section
namespace GaussCircle.Dual.Low
open Finset
open scoped Classical

variable {T ρ U ω : ℝ} {H J : ℕ}

private theorem near_fifth {x y : Sieve.Point} (h : Sieve.near J x y) :
    |x 4 - y 4| ≤ ((J:ℝ)^5)⁻¹ := by
  obtain ⟨n,hn,u⟩ := h 4
  rw [hn (by decide), Int.cast_zero,sub_zero] at u
  exact u

private theorem close {x y z : Sieve.Point}
    (a : Sieve.near J x (fold y)) (b : Sieve.near J x (fold z))
    (eq : label y = label z) : |y 4 - z 4| ≤ 2 * ((J:ℝ)^5)⁻¹ := by
  have l := abs_le.mp (near_fifth a)
  have r := abs_le.mp (near_fifth b)
  simp only [fold,ite_true,eq] at l r
  rw [abs_le]
  constructor <;> linarith only [l.1,l.2,r.1,r.2]

theorem fifth_nn (T ω : ℝ) (s : ℕ × ℕ) : 0 ≤ coeffs T ω s 4 := by
  change 0 ≤ 7*amplitude T s/(256*(s.2:ℝ)^5)
  unfold amplitude
  positivity

private theorem neighbors (R : Rectangle T ρ U H)
    (hj : 1 ≤ J) (scale : U^6 ≤ ρ*(J:ℝ)^6) (ω : ℝ) (x : Sieve.Point) :
    let Ω := sites H (band U)
    let d := 2*ρ*(100/U)^5
    ((univ.filter (fun s : Ω => Sieve.near J x (fold (coeffs T ω s.val)))).card:ℝ) ≤
      H * (1+2*d) * (10^8 * (J:ℝ)) := by
  intro Ω d
  have jp : 1 ≤ (J:ℝ) := by exact_mod_cast hj
  have dn : 0 ≤ d := by have := R.rho; have := R.u; unfold d; positivity
  let M := 10^7*J+1
  let F (s : Ω) := ((s.val.1,label (coeffs T ω s.val)), s.val.2 % M)
  let B := (Ico H (2*H) ×ˢ range (⌊2*d⌋₊+1)) ×ˢ range M
  have mem (s : Ω) : F s ∈ B := by
    have hi : coeffs T ω s.val 4 ≤ d := (le_abs_self _).trans (R.box ω s.property).1
    have hl : label (coeffs T ω s.val) ≤ ⌊2*d⌋₊ :=
      Nat.floor_mono (by linarith)
    exact mem_product.mpr ⟨mem_product.mpr ⟨(mem_product.mp s.property).1,
      mem_range.mpr (Nat.lt_succ_of_le hl)⟩,mem_range.mpr (Nat.mod_lt _ (Nat.succ_pos _))⟩
  apply le_trans (b := (B.card:ℝ))
  · apply Nat.cast_le.mpr
    apply card_le_card_of_injOn F (fun s _ => mem s)
    intro a ha b hb e
    obtain ⟨u,v⟩ := Prod.mk.inj e
    obtain ⟨row,lab⟩ := Prod.mk.inj u
    have dif := gap R b.property a.property row.symm (zero_lt_one.trans_le jp) scale
      (close (mem_filter.mp hb).2 (mem_filter.mp ha).2 lab.symm)
    refine Subtype.ext (Prod.ext row (Nat.ModEq.eq_of_abs_lt (show a.val.2 ≡ b.val.2 [MOD M] from v) ?_))
    have lt : |(b.val.2:ℝ)-a.val.2| < M := by unfold M; push_cast; linarith only [dif]
    exact_mod_cast lt
  · unfold B
    rw [card_product,card_product,card_range,card_range,Nat.card_Ico,show 2*H-H = H by omega]
    unfold M
    push_cast
    have dl := Nat.floor_le (by positivity : 0 ≤ 2*d)
    exact mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg H))
      (by linarith) (by positivity) (by positivity)

theorem count {p m : ℝ} (ht : 1 ≤ T) (lo : 13/21 ≤ p) (mh : m ≤ 1/2)
    (R : Rectangle T (T^p) (T^(p-m)) H) (ω : ℝ) :
    let J := length T p m
    let Ω := sites H (band (T^(p-m)))
    (Sieve.spacingPairs J (fun s : Ω => fold (coeffs T ω s.val)) : ℝ) ≤
      budget T p m Ω.card H := by
  intro J Ω
  have hj : 1 ≤ J := le_trans (by decide : 1 ≤ 2) (bounds ht lo mh).1
  rw [Sieve.spacingPairs,Sieve.pairCount,Nat.cast_sum]
  apply (sum_le_sum (fun i _ => neighbors R hj (scale ht lo mh) ω
    (fold (coeffs T ω i.val)))).trans
  rw [sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul]
  exact le_rfl

end GaussCircle.Dual.Low
