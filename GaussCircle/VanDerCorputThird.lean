module

public import GaussCircle.VanDerCorputShift

/-! Summing the two terms of the second derivative test after one
van der Corput shift. The shift parameter R is real, with no rounding
assumption and no implied constant depending on R. -/
@[expose] public noncomputable section
namespace GaussCircle.VanDerCorput

open Finset

private theorem sqrt_increment {x : ℝ} (hx : 1 ≤ x) :
    (Real.sqrt x)⁻¹ ≤ 2 * (Real.sqrt x - Real.sqrt (x-1)) := by
  have hp : 0 < x := by linarith
  have hp' : 0 < Real.sqrt x := by positivity
  apply (mul_le_mul_iff_of_pos_right hp').mp
  rw [inv_mul_cancel₀ hp'.ne']
  nlinarith [Real.sq_sqrt hp.le, Real.sq_sqrt (sub_nonneg.mpr hx),
    sq_nonneg (Real.sqrt x - Real.sqrt (x-1))]

theorem sum_inv_sqrt (K : ℤ) (hK : 0 ≤ K) :
    (∑ r ∈ Icc (0 : ℤ) K, (Real.sqrt (r : ℝ))⁻¹) ≤ 2*Real.sqrt K := by
  induction K using Int.induction_on with
  | zero => simp
  | pred i _ => omega
  | succ i ih =>
    have he : Icc (0 : ℤ) ((i:ℤ)+1) = insert ((i:ℤ)+1) (Icc (0 : ℤ) ↑i) := by
      ext j
      simp only [mem_Icc, mem_insert]
      omega
    have hn : ((i:ℤ)+1) ∉ Icc (0 : ℤ) ↑i := by simp
    rw [he, sum_insert hn]
    have hd := sqrt_increment (x := (i : ℝ)+1) (by simp)
    rw [add_sub_cancel_right] at hd
    have hi := ih (by omega)
    push_cast at hi ⊢
    linarith

private theorem correlation_sum (s : Finset ℤ) (f : ℤ → ℝ)
    {M R C : ℝ} (hM : 1 ≤ M) (hR : 1 ≤ R) (hC : 0 ≤ C)
    (hs : (s.card : ℝ) ≤ 2*M)
    (h : ∀ r : ℤ, 0 < r → (r : ℝ) ≤ R → ‖corr s f r‖ ≤
      C * (M/R + R * Real.sqrt R * (Real.sqrt r)⁻¹)) :
    (∑ r ∈ Icc (0 : ℤ) ⌊R⌋, ‖corr s f r‖) ≤ 2*M + C * (2*M + 2*R^2) := by
  have hm : 0 < M := by linarith
  have hr : 0 < R := by linarith
  have hk : 0 ≤ ⌊R⌋ := Int.floor_nonneg.mpr hr.le
  let t := Icc (0 : ℤ) ⌊R⌋
  let a := fun (r : ℤ) => if (0:ℤ) = r then 2*M else 0
  have hr' (r : ℤ) (hr' : r ∈ t) : ‖corr s f r‖ ≤
      a r + C * (M/R + R * Real.sqrt R * (Real.sqrt r)⁻¹) := by
    rcases (mem_Icc.mp hr').1.eq_or_lt with rfl | hp
    · rw [corr_zero, show a 0 = 2*M by simp [a]]
      exact hs.trans (le_add_of_nonneg_right (by positivity))
    · rw [show a r = 0 by simp [a, hp.ne], zero_add]
      exact h r hp (Int.le_floor.mp (mem_Icc.mp hr').2)
  refine (sum_le_sum hr').trans ?_
  have h₀ : (∑ r ∈ t, a r) = 2*M :=
    sum_ite_eq_of_mem t 0 (fun _ => 2*M) (mem_Icc.mpr ⟨le_rfl, hk⟩)
  rw [sum_add_distrib, h₀, ← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ hC
  apply add_le_add
  · have ht : (t.card : ℝ) ≤ 2*R := by
      unfold t
      rw [card_Icc_cast hk, Int.cast_zero]
      linarith [Int.floor_le R]
    exact (mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ M/R)).trans_eq (by field_simp)
  · have hu := (sum_inv_sqrt _ hk).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Int.floor_le R)) (by norm_num : (0:ℝ) ≤ 2))
    refine (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ R * Real.sqrt R)).trans_eq ?_
    rw [show R * Real.sqrt R * (2 * Real.sqrt R) = 2 * R * (Real.sqrt R)^2 by ring,
      Real.sq_sqrt hr.le]
    ring

/-- A process with a real shift length, for any clipped interval. -/
theorem shift_bound (s : Finset ℤ) (f : ℤ → ℝ)
    {a M R B : ℝ} (hM : 1 ≤ M) (hR : 1 ≤ R) (hRM : R ≤ M)
    (hs : ∀ i ∈ s, a ≤ (i : ℝ) ∧ (i : ℝ) ≤ a+M)
    (h : (∑ r ∈ Icc (0 : ℤ) ⌊R⌋, ‖corr s f r‖) ≤ B) :
    R * ‖∑ i ∈ s, e (f i)‖ ^ 2 ≤ 6*M * B := by
  have hm : 0 < M := by linarith
  have hr : 0 < R := by linarith
  have hk : 0 ≤ ⌊R⌋ := Int.floor_nonneg.mpr hr.le
  let N := Icc ⌈a-M⌉ ⌊a+M⌋
  have hc : (N.card : ℝ) ≤ 3*M := by
    refine (card_le_of_span (by positivity : 0 ≤ 2*M) ?_).trans (by linarith)
    intro i hi j hj _
    linarith [Int.ceil_le.mp (mem_Icc.mp hi).1, Int.le_floor.mp (mem_Icc.mp hj).2]
  have hn (i) (hi : i ∈ s) (j) (hj : j ∈ Icc (0 : ℤ) ⌊R⌋) : i-j ∈ N := by
    obtain ⟨u,v⟩ := mem_Icc.mp hj
    have u' : 0 ≤ (j : ℝ) := by exact_mod_cast u
    have v' := Int.le_floor.mp v
    rw [show N = Icc ⌈a-M⌉ ⌊a+M⌋ from rfl, mem_Icc, Int.ceil_le, Int.le_floor, Int.cast_sub]
    constructor <;> linarith [(hs i hi).1, (hs i hi).2]
  refine (mul_le_mul_of_nonneg_right (Int.lt_floor_add_one R).le
    (sq_nonneg _)).trans ((differencing s N f _ hk hn).trans ?_)
  exact mul_le_mul (by linarith) h (by positivity) (by positivity)

/-- Correlation estimates for third differences on any translated interval. -/
theorem third_derivative_on (s : Finset ℤ) (f : ℤ → ℝ)
    {a M R C : ℝ} (hM : 1 ≤ M) (hR : 1 ≤ R) (hRM : R ≤ M) (hC : 0 ≤ C)
    (hs : ∀ i ∈ s, a ≤ (i : ℝ) ∧ (i : ℝ) ≤ a+M)
    (h : ∀ r : ℤ, 0 < r → (r : ℝ) ≤ R → ‖corr s f r‖ ≤
      C * (M/R + R * Real.sqrt R * (Real.sqrt r)⁻¹)) :
    R * ‖∑ i ∈ s, e (f i)‖ ^ 2 ≤ 6*M * (2*M + C * (2*M + 2*R^2)) := by
  have hm : 0 < M := by linarith
  have hcard : (s.card : ℝ) ≤ 2*M := by
    refine (card_le_of_span hm.le ?_).trans (by linarith)
    intro i hi j hj _
    linarith [(hs i hi).1, (hs j hj).2]
  exact shift_bound s f hM hR hRM hs (correlation_sum s f hM hR hC hcard h)

/-- Van der Corput's A process with the correlation estimates arising from
a third derivative of size R⁻³. The lower-order term is retained. -/
theorem third_derivative (s : Finset ℤ) (f : ℤ → ℝ)
    {M R C : ℝ} (hM : 1 ≤ M) (hR : 1 ≤ R) (hRM : R ≤ M) (hC : 0 ≤ C)
    (hs : ∀ i ∈ s, M ≤ (i : ℝ) ∧ (i : ℝ) ≤ 2*M)
    (h : ∀ r : ℤ, 0 < r → (r : ℝ) ≤ R → ‖corr s f r‖ ≤
      C * (M/R + R * Real.sqrt R * (Real.sqrt r)⁻¹)) :
    R * ‖∑ i ∈ s, e (f i)‖ ^ 2 ≤ 6*M * (2*M + C * (2*M + 2*R^2)) := by
  exact third_derivative_on s f hM hR hRM hC (a := M)
    (fun i hi => by simpa [two_mul] using hs i hi) h

end GaussCircle.VanDerCorput
