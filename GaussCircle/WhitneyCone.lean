module

public import GaussCircle.WhitneyGrid

/-! The cone plate coordinates on p. 21, with the factorials absorbed
into the binomial coefficients of the moment curve. -/
@[expose] public noncomputable section
namespace GaussCircle.Sieve.Separation.Whitney
open Finset

/-- The constant terms at the common center cancel. -/
theorem cone_expansion (t t' c r : ℝ) (n : ℕ) :
    (t^n - t'^n)/r = ∑ m ∈ Icc 1 n,
      ((t-c)^m - (t'-c)^m)/r * (n.choose m : ℝ) * c^(n-m) := by
  have expand (x : ℝ) :
      x^n = ∑ m ∈ range (n+1), (x-c)^m * c^(n-m) * (n.choose m : ℝ) := by
    rw [← add_pow, sub_add_cancel]
  rw [expand t, expand t', ← sum_sub_distrib, sum_range_eq_add_Ico _ (Nat.succ_pos n),
    Nat.succ_eq_add_one, Ico_add_one_right_eq_Icc, pow_zero, pow_zero, sub_self,
    zero_add, sum_div]
  apply sum_congr rfl
  intro m _
  ring

theorem cone_coefficient {t t' c r : ℝ} (hr : 0 < r)
    (ht : |t-c| ≤ 5*r) (ht' : |t'-c| ≤ 5*r) (m : ℕ) (hm : 1 ≤ m) :
    |((t-c)^m - (t'-c)^m)/r| ≤ 2*5^m*r^(m-1) := by
  rw [abs_div, abs_of_pos hr, div_le_iff₀ hr]
  refine (abs_sub _ _).trans ?_
  rw [abs_pow, abs_pow]
  refine (add_le_add (pow_le_pow_left₀ (abs_nonneg _) ht m)
    (pow_le_pow_left₀ (abs_nonneg _) ht' m)).trans_eq ?_
  rw [mul_pow, mul_assoc (2*5^m), ← pow_succ, Nat.sub_add_cancel hm]
  ring

/-- The normalized chord lies in the plate centered at the first Whitney
cell. Its first coefficient is bounded away from zero in either orientation. -/
theorem cone_plate {J : ℕ} {k l : Fin J} {i : Fin (depth J)} (h : tag k l = some i) :
    let t := ((k.val : ℝ)+1)/J
    let t' := ((l.val : ℝ)+1)/J
    let r := mesh i.val
    let c := ((cell k i.val : ℝ)+1/2)*r
    (∀ n : ℕ, 1 ≤ n → n ≤ 5 →
      (t^n - t'^n)/r = ∑ m ∈ Icc 1 n,
        ((t-c)^m - (t'-c)^m)/r * (n.choose m : ℝ) * c^(n-m)) ∧
    (∀ m : ℕ, 1 ≤ m → |((t-c)^m - (t'-c)^m)/r| ≤ 2*5^m*r^(m-1)) ∧
    1 ≤ |(t-t')/r| ∧ |(t-t')/r| ≤ 4 := by
  intro t t' r c
  have jp : 0 < (J : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt k.isLt)
  have rp : 0 < r := mesh_pos _
  have span : r ≤ |t-t'| ∧ |t-t'| ≤ 4*r := by
    obtain ⟨_, lo, hi⟩ := tag_span h
    dsimp only [t, t']
    rw [← sub_div, add_sub_add_right_eq_sub, abs_div, abs_of_pos jp,
      le_div_iff₀ jp, div_le_iff₀ jp, mul_comm r, mul_right_comm 4 r]
    exact ⟨lo.le, hi⟩
  have ht : |t-c| ≤ r := by
    obtain ⟨lo, hi⟩ := location k i.val
    dsimp only [t, c, r]
    rw [abs_le, le_sub_iff_add_le, sub_le_iff_le_add, le_div_iff₀ jp, div_le_iff₀ jp]
    constructor <;> linarith only [lo, hi, mul_pos jp (mesh_pos i.val)]
  have ht' : |t'-c| ≤ 5*r := by
    apply (abs_sub_le t' t c).trans
    rw [abs_sub_comm t' t]
    linarith only [span.2, ht]
  refine ⟨fun n _ _ => cone_expansion t t' c r n,
    cone_coefficient rp (ht.trans (by linarith only [rp])) ht', ?_⟩
  rw [abs_div, abs_of_pos rp, one_le_div rp, div_le_iff₀ rp]
  exact span

end GaussCircle.Sieve.Separation.Whitney
