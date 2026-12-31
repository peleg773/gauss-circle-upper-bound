module

public import GaussCircle.SmallHSecond
public import GaussCircle.VanDerCorputThird

/-! Bounds for the actual reciprocal blocks in (1). The second and third
derivative estimates apply to every block. Their common upper envelope
settles the small-harmonic bound up to h = 2/63 and also bounds the outer
parts of the m interval for larger h. -/
@[expose] public noncomputable section
namespace GaussCircle.SmallH

open VanDerCorput

private theorem reciprocal_corr {M R X U c : ℝ} (d : ℝ)
    (hM : 1 ≤ M) (hr : 0 < R) (hR : R^3 * U = M^4) (hU : 0 < U)
    (hx : U ≤ X) (hX : X ≤ 2*U) (hc : |c| ≤ 1)
    {s : Finset ℤ} (hs : Inside M s) (hcon : Consecutive s)
    (r : ℤ) (hr' : 0 < r) (hrR : (r : ℝ) ≤ R) :
    ‖corr s (fun i => X/(4*i+c) + d) r‖ ≤
      200000 * (M/R + R * Real.sqrt R * (Real.sqrt r)⁻¹) := by
  let D := Real.sqrt r / (R * Real.sqrt R)
  have hm : 0 < M := by linarith
  have hr₀ : (0:ℝ) < r := by exact_mod_cast hr'
  have hd : 0 < D := by unfold D; positivity
  have hD : D^2 = r*U/M^4 := by
    unfold D
    rw [div_pow, mul_pow, Real.sq_sqrt hr₀.le, Real.sq_sqrt hr.le, ← hR]
    field_simp
  have hlo : Inside M (overlap s r) := fun i hi => hs i (Finset.mem_filter.mp hi).1
  have hup : ∀ i ∈ overlap s r, M ≤ ((i+r : ℤ) : ℝ) ∧ ((i+r : ℤ) : ℝ) ≤ 2*M :=
    fun i hi => hs _ (Finset.mem_filter.mp hi).2
  have hcurv := curved_correlation hM hc hlo hr'.le hup hU hx hX hD d
  refine (Curved.bound hM hlo (hcon.overlap r) hd hcurv).trans ?_
  have h₁ : D ≤ 1/R := by
    unfold D
    rw [div_le_div_iff₀ (by positivity) hr, one_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hrR) hr.le
  have h₂ : D⁻¹ = R * Real.sqrt R * (Real.sqrt r)⁻¹ := by
    unfold D
    rw [inv_div, div_eq_mul_inv]
  rw [h₂, ← mul_one_div M R]
  gcongr

/-- The estimate for one harmonic, before summing over the prefix.
In these variables R³ = M⁴/U and the main term is M / √R. -/
theorem reciprocal_third {M R X U c : ℝ} (d : ℝ)
    (hM : 1 ≤ M) (hR : 1 ≤ R) (hrm : R^2 ≤ M) (he : R^3 * U = M^4)
    (hU : 0 < U) (hx : U ≤ X) (hX : X ≤ 2*U) (hc : |c| ≤ 1)
    {s : Finset ℤ} (hs : Inside M s) (hcon : Consecutive s) :
    R * ‖∑ i ∈ s, e (X/(4*i+c) + d)‖ ^ 2 ≤ 3000^2 * M^2 := by
  have hr : 0 < R := by linarith
  have hr' : R ≤ M := by nlinarith
  have hm : 0 < M := by linarith
  have hh := reciprocal_corr d hM hr he hU hx hX hc hs hcon
  refine (third_derivative _ _ hM hR hr' (by norm_num : (0:ℝ) ≤ 200000) hs hh).trans ?_
  nlinarith only [mul_le_mul_of_nonneg_left hrm hm.le, sq_nonneg M]

variable {T : ℝ} (b : Block T)

/-- Third derivative bound with the shorter second derivative estimate
covering the part where the lower order term would dominate. -/
theorem block_third (hT : 4 ≤ T) : b.S ≤ 800000 * T ^ (b.p/6 + b.m/2) := by
  have ht : 0 < T := by linarith
  have ht' : 1 ≤ T := by linarith
  rcases le_total (2*b.p) (3*b.m) with hpm | hpm
  · exact (block_second b hT).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le ht' (by linarith)) (by norm_num))
  obtain ⟨hm, hp, hh⟩ := b.parameters hT
  unfold h at hh
  let R := T ^ (b.m - b.p/3)
  have hR : 1 ≤ R := Real.one_le_rpow ht' (by linarith)
  have hr : 0 < R := by linarith
  have hrm : R^2 ≤ b.M := by
    unfold R
    rw [M_eq b hT, ← Real.rpow_mul_natCast ht.le]
    apply Real.rpow_le_rpow_of_exponent_le ht'
    push_cast
    linarith
  have he : R^3 * (b.H*T) = b.M^4 := by
    unfold R
    rw [HT_eq b hT, M_eq b hT, ← Real.rpow_mul_natCast ht.le, ← Real.rpow_mul_natCast ht.le,
      ← Real.rpow_add ht]
    congr 1
    push_cast
    ring
  have hpow : R * (T ^ (b.p/6 + b.m/2))^2 = b.M^2 := by
    unfold R
    rw [M_eq b hT, ← Real.rpow_mul_natCast ht.le, ← Real.rpow_mul_natCast ht.le, ← Real.rpow_add ht]
    congr 1
    push_cast
    ring
  have hH : 0 < b.H := by linarith [b.Hge]
  have hu : 0 < b.H*T := by positivity
  have hb : 0 ≤ 3000 * T ^ (b.p/6 + b.m/2) := by positivity
  refine (block_of_reciprocal b hT hb ?_).trans (by linarith)
  intro X c d hx hX hc
  have hs := reciprocal_third d (M_ge b hT) hR hrm he hu hx hX hc
    (indices_inside b) (indices_consecutive b)
  apply le_of_sq_le_sq _ hb
  apply (mul_le_mul_iff_of_pos_left hr).mp
  refine hs.trans_eq ?_
  rw [← hpow]
  ring

theorem block_min (hT : 4 ≤ T) :
    b.S ≤ 800000 * T ^ min (b.p/2) (b.p/6 + b.m/2) := by
  rw [min_def]
  split
  · exact block_second b hT
  · exact block_third b hT

theorem block_three_tenths (hT : 4 ≤ T) :
    b.S ≤ 800000 * T ^ (3*(1+h b.p b.m)/10) := by
  refine (block_min b hT).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by linarith) ?_) (by norm_num))
  unfold h
  rw [min_def]
  split <;> linarith

/-- The precise exponent of Branch.small in the outer two ranges. -/
theorem block_small_power (hT : 4 ≤ T) (hp : 3*b.p ≤ 4*b.m ∨ 9*b.m ≤ 5*b.p) :
    b.S ≤ 800000 * T ^ max (2*(1+h b.p b.m)/7) (2*b.m - h b.p b.m - 1) := by
  refine (block_min b hT).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by linarith) (le_trans ?_ (le_max_left _ _))) (by norm_num))
  unfold h
  rcases hp with hp | hp
  · exact (min_le_left _ _).trans (by linarith)
  · exact (min_le_right _ _).trans (by linarith)

/-- Uniform bound at the target exponent. The unhandled region has
h > 2/63, p > 13/21 and p + 3m > 13/7 simultaneously. -/
theorem block_theta (hT : 4 ≤ T)
    (hs : h b.p b.m ≤ 2/63 ∨ b.p ≤ 13/21 ∨ b.p + 3*b.m ≤ 13/7) :
    b.S ≤ 800000 * T ^ θ := by
  rcases hs with hh | hp | hm
  · refine (block_three_tenths b hT).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by linarith) ?_) (by norm_num))
    unfold θ
    linarith
  · exact block_second_theta b hT hp
  · refine (block_third b hT).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by linarith) ?_) (by norm_num))
    unfold θ
    linarith

theorem small_h_uniform :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 4 ≤ T → ∀ b : Block T,
      h b.p b.m ≤ 2/63 → b.S ≤ C * T ^ θ :=
  ⟨800000, by norm_num, fun _ hT b hh => block_theta b hT (.inl hh)⟩

end GaussCircle.SmallH
