module

public import GaussCircle.CubicDerivative

/-! The exponent pair (1/6, 2/3) in the form needed at the Fourier
cutoff. M is length, A amplitude, B the intended upper bound.
The condition A M³ ≤ B⁶ encodes the main term; M ≤ A B handles the
first derivative range. -/

@[expose] public noncomputable section
namespace GaussCircle.Cubic

open VanDerCorput Finset Real

variable {M A B R : ℝ} {L : Finset ℤ} {f : ℝ → ℝ}

private theorem length_bound (hl : Inside M L) (hm : 0 < M)
    (i : ℤ) (hi : i ∈ L) (j : ℤ) (hj : j ∈ L) (_ : i ≤ j) :
    (j-i:ℝ) ≤ 500*M := by linarith [(hl i hi).1,(hl j hj).2]

private theorem second_test {V : ℝ} (hl : Inside M L) (hc : Consecutive L)
    (hm : 1 ≤ M) (g : ℤ → ℝ) (hv : 0 < V)
    (hs : ∀ i ∈ L, ∀ j ∈ L, i ≤ j →
      V^2/10^20 * (j-i:ℝ) ≤ step g j - step g i ∧
      step g j - step g i ≤ 10^20*V^2 * (j-i:ℝ)) :
    ‖∑ i ∈ L, e (g i)‖ ≤ 10^36 * (M*V + V⁻¹) := by
  have hm' : 0 < M := by linarith
  have ht := second_derivative L hc g (A := 10^40)
    (show 0 < V/10^10 by positivity) (by norm_num) (by linarith : 1 ≤ 500*M)
    (length_bound hl hm') (by
      intro i hi j hj hij
      rw [div_pow, ← pow_mul, show 10*2 = 20 by rfl,
        show (10:ℝ)^40*(V^2/10^20) = 10^20*V^2 by ring]
      exact hs i hi j hj hij)
  apply ht.trans
  rw [inv_div, div_eq_mul_inv _ V]
  linarith [mul_pos hm' hv, inv_pos.mpr hv]

private theorem corr_bound (s : Smooth M A f) (hl : Inside M L) (hc : Consecutive L)
    (hm : 1 ≤ M) (hr : 1 ≤ R) (he : R^3*A = M^3)
    (r : ℤ) (hr' : 0 < r) (hu : (r:ℝ) ≤ R) :
    ‖corr L (sample f) r‖ ≤ 10^36 * (M/R + R*√R*(√(r:ℝ))⁻¹) := by
  have hM : 0 < M := by linarith
  have hR : 0 < R := by linarith
  have hp : 0 < (r:ℝ) := by exact_mod_cast hr'
  let V := √(r:ℝ)/(R*√R)
  have hv : 0 < V := by unfold V; positivity
  have hV : V^2 = A/M^3*r := by
    unfold V
    rw [div_pow, mul_pow, sq_sqrt hp.le, sq_sqrt hR.le]
    field_simp
    linarith
  have ht : Inside M (overlap L r) := fun i hi => hl i (mem_filter.mp hi).1
  unfold corr
  apply (second_test ht (hc.overlap r) hm _ hv ?_).trans
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    unfold V
    rw [inv_div, ← div_eq_mul_inv, ← mul_div_assoc, add_le_add_iff_right]
    field_simp
    exact sqrt_le_sqrt hu
  · intro i hi j hj hij
    rw [hV, show A/M^3*r/10^20 = A/(10^20*M^3)*r by ring,
      show 10^20*(A/M^3*r) = 10^20*A/M^3*r by ring]
    exact s.third_step hm hl r hp i hi j hj hij

private theorem third_test (s : Smooth M A f) (hl : Inside M L) (hc : Consecutive L)
    (hm : 1 ≤ M) (hr : 1 ≤ R) (he : R^3*A = M^3) (hrm : R^2 ≤ M) :
    R * ‖∑ i ∈ L, e (sample f i)‖^2 ≤ 10^41*M^2 := by
  have hM : 0 < M := by linarith
  have hR : 0 < R := by linarith
  have hk := Int.floor_nonneg.mpr hR.le
  let N := Icc ⌈-M⌉ ⌊500*M⌋
  have hn (i : ℤ) (hi : i ∈ L) (j : ℤ) (hj : j ∈ Icc 0 ⌊R⌋) : i-j ∈ N := by
    obtain ⟨hi₁,hi₂⟩ := hl i hi
    obtain ⟨hj₁,hj₂⟩ := mem_Icc.mp hj
    have hj' : 0 ≤ (j:ℝ) := by exact_mod_cast hj₁
    rw [mem_Icc, Int.ceil_le, Int.le_floor, Int.cast_sub]
    constructor <;> nlinarith [Int.le_floor.mp hj₂]
  have hn' : (N.card:ℝ) ≤ 502*M := by
    refine (card_le_of_span (by linarith : 0 ≤ 501*M) ?_).trans (by linarith)
    intro i hi j hj _
    linarith [Int.ceil_le.mp (mem_Icc.mp hi).1, Int.le_floor.mp (mem_Icc.mp hj).2]
  let t := Icc (0:ℤ) ⌊R⌋
  have ht : (t.card:ℝ) ≤ 2*R := by
    unfold t
    rw [card_Icc_cast hk, Int.cast_zero]
    linarith [Int.floor_le R]
  have hb (r : ℤ) (h : r ∈ t) : ‖corr L (sample f) r‖ ≤
      (if (0:ℤ) = r then 501*M else 0) + 10^36*(M/R + R*√R*(√(r:ℝ))⁻¹) := by
    rcases (mem_Icc.mp h).1.eq_or_lt with rfl | hp
    · rw [corr_zero, ite_eq_left rfl]
      apply le_trans _ (le_add_of_nonneg_right (by positivity))
      exact (card_le_of_span (by positivity : 0 ≤ 500*M) (length_bound hl hM)).trans (by linarith)
    · rw [ite_eq_right hp.ne, zero_add]
      exact corr_bound s hl hc hm hr he _ hp (Int.le_floor.mp (mem_Icc.mp h).2)
  have hsum : (∑ r ∈ t, ‖corr L (sample f) r‖) ≤ 10^37*M := by
    apply (sum_le_sum hb).trans
    rw [sum_add_distrib, sum_ite_eq_of_mem _ 0 (fun _ => 501*M) (mem_Icc.mpr ⟨le_rfl,hk⟩),
      ← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
    have h₁ : (t.card:ℝ)*(M/R) ≤ 2*M :=
      (mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ M/R)).trans_eq (by field_simp)
    have h₂ : R*√R*(∑ r ∈ t, (√(r:ℝ))⁻¹) ≤ 2*R^2 := by
      have h := (sum_inv_sqrt _ hk).trans
        (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (Int.floor_le R)) (by norm_num : (0:ℝ) ≤ 2))
      apply (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ R*√R)).trans
      rw [show R*√R*(2*√R) = 2*R*(√R)^2 by ring, sq_sqrt hR.le]
      exact le_of_eq (by ring)
    linarith
  apply (mul_le_mul_of_nonneg_right (Int.lt_floor_add_one R).le (sq_nonneg _)).trans
  apply (differencing L N (sample f) _ hk hn).trans
  apply (mul_le_mul (mul_le_mul_of_nonneg_left hn' (by norm_num : (0:ℝ) ≤ 2)) hsum
    (by positivity) (by positivity)).trans
  nlinarith [sq_nonneg M]


private theorem choose_shift (hp : 0 < B) (hm : B ≤ M) (ha : B^2 ≤ A)
    (h : A*M^3 ≤ B^6) :
    ∃ R : ℝ, 1 ≤ R ∧ R^3*A = M^3 ∧ R^2 ≤ M ∧ M^2 ≤ R*B^2 := by
  have hM : 0 < M := by linarith
  have hA : 0 < A := by linarith [pow_pos hp 2]
  let R := (M^3/A) ^ (1/3 : ℝ)
  have hR : 0 < R := by unfold R; positivity
  have eq : R^3 = M^3/A := by
    unfold R
    rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ M^3/A)]
    norm_num
  have ha' : A ≤ M^3 := by
    apply (mul_le_mul_iff_left₀ (show 0 < M^3 by positivity)).mp
    apply h.trans
    convert pow_le_pow_left₀ hp.le hm 6 using 1
    ring
  have he : R^3*A = M^3 := by rw [eq]; field_simp
  refine ⟨R, ?_, he, ?_, ?_⟩
  · apply (pow_le_pow_iff_left₀ zero_le_one hR.le (by decide : 3 ≠ 0)).mp
    rw [eq, one_pow, le_div_iff₀ hA, one_mul]
    exact ha'
  · have hu : M^3 ≤ A^2 := by
      apply (mul_le_mul_iff_right₀ hA).mp
      apply h.trans
      convert pow_le_pow_left₀ (by positivity : 0 ≤ B^2) ha 3 using 1 <;> ring
    apply (pow_le_pow_iff_left₀ (sq_nonneg R) hM.le (by decide : 3 ≠ 0)).mp
    rw [← pow_mul, Nat.mul_comm, pow_mul, eq, div_pow, div_le_iff₀ (by positivity : 0 < A^2), sq]
    exact mul_le_mul_of_nonneg_left hu (by positivity)
  · apply (pow_le_pow_iff_left₀ (sq_nonneg M) (by positivity : 0 ≤ R*B^2)
      (by decide : 3 ≠ 0)).mp
    rw [mul_pow, eq, div_mul_eq_mul_div, le_div_iff₀ hA]
    convert mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ M^3) using 1 <;> ring

/-- Uniform exponential sum estimate below the discrepancy cutoff. -/
theorem exponent_pair (s : Smooth M A f) (hl : Inside M L) (hc : Consecutive L)
    (hM : 0 < M) (hA : 0 < A) (hb : 1 ≤ B) (hm : M ≤ B^2)
    (ha : M ≤ A*B) (h : A*M^3 ≤ B^6) :
    ‖∑ i ∈ L, e (sample f i)‖ ≤ 10^49 * B := by
  have hB : 0 < B := by linarith
  rcases le_total M B with ht | ht
  · exact (norm_sum_e_le _ _).trans
      ((card_le_of_span (by positivity : 0 ≤ 500*M) (length_bound hl hM)).trans (by linarith))
  have hm' := hb.trans ht
  rcases le_total (10^21*A) M with hu | hu
  · apply (first_derivative L hc (sample f) 0 (show 0 < A/(10^20*M) by positivity) ?_ ?_).trans
    · rw [inv_div, ← mul_div_assoc, div_le_iff₀ hA]
      linarith [mul_pos hB hA]
    · intro i hi j hj hij
      have hp : (i:ℝ) ≤ j := by exact_mod_cast hij
      exact sub_nonneg.mp (le_trans (mul_nonneg (by positivity) (sub_nonneg.mpr hp))
        (s.second_step hm' hl i hi j hj hij).1)
    · right
      intro i hi
      obtain ⟨u,v⟩ := s.first_step hm' hl i hi
      have hv : 10^20*A/M ≤ 1/2 := (div_le_iff₀ hM).mpr (by linarith)
      rw [Int.cast_zero]
      constructor <;> linarith
  rcases le_total A (B^2) with ht' | ht'
  · have hv : 0 < √A/M := by positivity
    have hv' : (√A/M)^2 = A/M^2 := by rw [div_pow, sq_sqrt hA.le]
    apply (second_test hl hc hm' (sample f) hv ?_).trans
    · rw [mul_div_cancel₀ _ hM.ne', inv_div]
      have hu' : M/√A ≤ 10^11*B := by
        rw [div_le_iff₀ (by positivity : 0 < √A)]
        apply le_of_sq_le_sq _ (by positivity)
        rw [mul_pow, sq_sqrt hA.le]
        have hu'' := mul_le_mul hu hm hM.le (by positivity)
        linarith [mul_pos hA (sq_pos_of_pos hB)]
      have hq : √A ≤ B := (Real.sqrt_le_iff).mpr ⟨hB.le, ht'⟩
      linarith
    · intro i hi j hj hij
      rw [hv', show A/M^2/10^20 = A/(10^20*M^2) by ring, ← mul_div_assoc]
      exact s.second_step hm' hl i hi j hj hij
  · obtain ⟨R,hr,he,h₁,h₂⟩ := choose_shift hB ht ht' h
    have hp : 0 < R := by linarith
    have hu' := third_test s hl hc hm' hr he h₁
    apply le_of_sq_le_sq _ (by positivity)
    apply (mul_le_mul_iff_right₀ hp).mp
    apply hu'.trans
    linarith [mul_pos hp (sq_pos_of_pos hB)]

end GaussCircle.Cubic
