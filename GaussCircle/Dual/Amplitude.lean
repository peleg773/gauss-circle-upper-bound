module

public import GaussCircle.Dual.Middle
public import GaussCircle.SmallHSaddle

/-! Removing the saddle weights by Abel summation and aligning the
resulting clipped rows over an integer harmonic block. -/
@[expose] public noncomputable section
namespace GaussCircle.Dual
open Finset VanDerCorput SmallH

/-- Choose an interval attaining the largest unweighted partial sum. -/
private theorem abel_max (s : Finset ℤ) (z : ℤ → ℂ) (w : ℤ → ℝ) (C : ℝ)
    (hs : Consecutive s) (hC : 0 ≤ C)
    (hw : ∀ i ∈ s, 0 ≤ w i ∧ w i ≤ C)
    (hm : ∀ i ∈ s, ∀ j ∈ s, i ≤ j → w j ≤ w i) :
    ∃ t ⊆ s, Consecutive t ∧
      ‖∑ i ∈ s, (w i : ℂ) * z i‖ ≤ C * ‖∑ i ∈ t, z i‖ := by
  classical
  let clips := s.powerset.filter Consecutive
  have hn : clips.Nonempty := ⟨s, mem_filter.mpr ⟨mem_powerset.mpr subset_rfl, hs⟩⟩
  obtain ⟨t,ht,hmax⟩ := exists_max_image clips (fun t => ‖∑ i ∈ t, z i‖) hn
  obtain ⟨ht,hc⟩ := mem_filter.mp ht
  refine ⟨t,mem_powerset.mp ht,hc,SmallH.abel s z w C _ hs hC (norm_nonneg _) hw hm ?_⟩
  exact fun u hu huc => hmax u (mem_filter.mpr ⟨mem_powerset.mpr hu,huc⟩)

/-- Every consecutive clip of positive frequencies has natural endpoints. -/
private theorem nat_clip {t : Finset ℤ} (hc : Consecutive t) (hp : ∀ q ∈ t, 0 < q) :
    ∃ l u : ℕ, ∀ q : ℕ, q ∈ Ico l u ↔ (q : ℤ) ∈ t := by
  rcases t.eq_empty_or_nonempty with rfl | hn
  · exact ⟨0,0,by simp⟩
  have hlo := t.min'_mem hn
  have hhi := t.max'_mem hn
  have := hp _ hlo
  refine ⟨(t.min' hn).toNat, (t.max' hn).toNat + 1, fun q => ?_⟩
  rw [mem_Ico]
  constructor
  · intro hq
    exact hc hlo hhi (by omega) (by omega)
  · intro hq
    have := t.min'_le _ hq
    have := t.le_max' _ hq
    omega

private theorem dualSum_row {T : ℝ} (b : Block T) {H : ℕ} {c : ℝ}
    (hT : 4 ≤ T) (hh : b.H = H) (hc : |c| ≤ 1) (i : ℕ) (hi : i ∈ Ico H (2*H)) :
    ∃ l u : ℕ, Ico l u ⊆ band (T^(b.p-b.m)) ∧
      ‖dualSum b ((i : ℝ)*T) c‖ ≤ 32 * T^(b.m-b.p/2) * ‖∑ q ∈ Ico l u, row T (c/4) i q‖ := by
  have ht : 0 < T := by linarith
  have hH : 0 < b.H := by linarith [b.Hge]
  have hx : b.H*T ≤ (i : ℝ)*T := by
    rw [hh]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (mem_Ico.mp hi).1) ht.le
  have hX : (i : ℝ)*T ≤ 2*(b.H*T) := by
    rw [hh, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (mem_Ico.mp hi).2.le) ht.le
  let X := (i : ℝ)*T
  let s := frequencies b X c
  have hp : 0 < X := (by positivity : 0 < b.H*T).trans_le hx
  have hq (q) (h : q ∈ s) := (mem_frequencies b hT hx hX hc q).mp h
  have hr (q) (h : q ∈ s) := saddle_range b hT hx hX hc (hq q h).1 (hq q h).2
  have hw (q) (h : q ∈ s) : 0 ≤ saddleWeight X q ∧ saddleWeight X q ≤ 32 * T^(b.m-b.p/2) := by
    have := (hq q h).1
    exact ⟨by unfold saddleWeight; positivity, saddleWeight_le (by linarith)
      (by rwa [← HT_eq b hT]) (by rwa [← HT_eq b hT]) q (hr q h).1⟩
  have hm (q) (h : q ∈ s) (r) (_ : r ∈ s) (hqr : q ≤ r) :
      saddleWeight X r ≤ saddleWeight X q := by
    have := (hq q h).1
    unfold saddleWeight
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    gcongr
  let z := fun q : ℤ => e (Real.sqrt (X*q) - c/4*q)
  obtain ⟨t,hs,hcon,hbound⟩ := abel_max s z (saddleWeight X) _
    (frequencies_consecutive b hp) (by positivity) hw hm
  have hpos (q) (h : q ∈ t) := (hq q (hs h)).1
  obtain ⟨l,u,he⟩ := nat_clip hcon hpos
  refine ⟨l,u,?_,hbound.trans_eq ?_⟩
  · intro q h
    have hqr := hr _ (hs ((he q).mp h))
    rw [Int.cast_natCast, dualLength] at hqr
    rw [band, mem_Icc, Nat.ceil_le, Nat.le_floor_iff (by positivity)]
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) q]
  · congr 2
    symm
    refine sum_bij (fun q _ => (q : ℤ)) (fun q h => (he q).mp h)
      (fun _ _ _ _ h => by exact_mod_cast h) ?_ ?_
    · intro q h
      have hq' := Int.toNat_of_nonneg (hpos q h).le
      exact ⟨q.toNat,(he _).mpr (by rwa [hq']),hq'⟩
    · intro q _
      rw [row, osc_eq_e, mul_comm T (i : ℝ)]
      simp only [z,X,Int.cast_natCast]

/-- Adding the unused harmonics in the dyad only increases a nonnegative sum. -/
private theorem harmonic_le {T : ℝ} (b : Block T) {H : ℕ} (hh : b.H = H)
    (f : ℝ → ℝ) (hf : ∀ x, 0 ≤ f x) :
    (∑ j ∈ b.harmonics, f j) ≤ ∑ i ∈ Ico H (2*H), f i := by
  have bounds (j) (hj : j ∈ b.harmonics) : (H : ℤ) ≤ j ∧ j < 2*(H : ℤ) := by
    obtain ⟨hl,hu⟩ := (b.mem_harmonics j).mp hj
    have hu' := hu.trans_le b.prefix_hi
    rw [hh] at hl hu'
    exact_mod_cast And.intro hl hu'
  refine sum_le_sum_of_injOn Int.toNat ?_ ?_ ?_ (fun _ _ _ => hf _)
  · intro i hi j hj hij
    have := bounds i hi
    have := bounds j hj
    omega
  · intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    have := bounds j hj
    exact mem_Ico.mpr (by omega)
  · intro j hj
    have := bounds j hj
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega : 0 ≤ j)]

/-- Rotate each nonzero summand to the positive real axis. -/
private theorem align_rows (s : Finset ℕ) (z : ℕ → ℂ) :
    ∃ a : ℕ → ℂ, (∀ i, ‖a i‖ ≤ 1) ∧ ‖∑ i ∈ s, a i * z i‖ = ∑ i ∈ s, ‖z i‖ := by
  let a := fun i => (‖z i‖ : ℂ) / z i
  refine ⟨a,?_,?_⟩
  · intro i
    by_cases hi : z i = 0
    · simp [a,hi]
    dsimp only [a]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr hi)]
  · have he (i) (_ : i ∈ s) : a i * z i = (‖z i‖ : ℂ) := by
      by_cases hi : z i = 0
      · simp [hi]
      exact div_mul_cancel₀ _ hi
    rw [sum_congr rfl he, ← Complex.ofReal_sum, Complex.norm_real,
      Real.norm_of_nonneg (sum_nonneg fun _ _ => norm_nonneg _)]

/-- Remove the saddle weights with one clip and one coefficient per row.
Since `row` subtracts its linear phase, the common shift is `c/4`. -/
theorem dualSum_rows {T : ℝ} (b : Block T) {H : ℕ} {c : ℝ}
    (hT : 4 ≤ T) (hh : b.H = H) (hc : |c| ≤ 1) :
    ∃ (l u : ℕ → ℕ) (a : ℕ → ℂ), (∀ i, ‖a i‖ ≤ 1) ∧
      (∀ i ∈ Ico H (2*H), Ico (l i) (u i) ⊆ band (T^(b.p-b.m))) ∧
      (∑ j ∈ b.harmonics, ‖SmallH.dualSum b ((j : ℝ)*T) c‖) ≤
        32 * T^(b.m-b.p/2) * ‖rowSum T (c/4) H l u a‖ := by
  choose! l u hincl hrow using dualSum_row b hT hh hc
  obtain ⟨a,ha,he⟩ := align_rows (Ico H (2*H)) (fun i => ∑ q ∈ Ico (l i) (u i), row T (c/4) i q)
  refine ⟨l,u,a,ha,hincl,?_⟩
  rw [rowSum,he,mul_sum]
  exact (harmonic_le b hh (fun x => ‖dualSum b (x*T) c‖) (fun _ => norm_nonneg _)).trans
    (sum_le_sum hrow)

end GaussCircle.Dual
