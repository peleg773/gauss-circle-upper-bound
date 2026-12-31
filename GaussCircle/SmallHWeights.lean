module

public import GaussCircle.SmallHDual
public import GaussCircle.SmallHSecond

/-! The dual estimate with the inverse-square-root Hessian weight and
the exact powers of the disk parameters. -/
@[expose] public noncomputable section
namespace GaussCircle.SmallH
open VanDerCorput Finset

/-- Abel summation for a nonnegative decreasing weight on a clipped interval. -/
theorem abel (s : Finset ℤ) (z : ℤ → ℂ) (w : ℤ → ℝ) (C B : ℝ)
    (hc : Consecutive s) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hw : ∀ i ∈ s, 0 ≤ w i ∧ w i ≤ C)
    (hm : ∀ i ∈ s, ∀ j ∈ s, i ≤ j → w j ≤ w i)
    (hz : ∀ t ⊆ s, Consecutive t → ‖∑ i ∈ t, z i‖ ≤ B) :
    ‖∑ i ∈ s, (w i : ℂ) * z i‖ ≤ C*B := by
  induction s using Finset.induction_on_max generalizing w C with
  | empty => simp only [sum_empty, norm_zero]; positivity
  | insert a s ha ih =>
    have ha' := mem_insert_self a s
    have hsub : s ⊆ insert a s := subset_insert _ _
    have hn : a ∉ s := fun h => (ha a h).false
    have hc' : Consecutive s := by
      intro i j k hi hk hij hjk
      exact (mem_insert.mp (hc (hsub hi) (hsub hk) hij hjk)).resolve_left (hjk.trans_lt (ha k hk)).ne
    have hwa := hw a ha'
    have h₁ := ih (fun i => w i - w a) (C - w a) hc' (sub_nonneg.mpr hwa.2)
      (fun i hi => ⟨sub_nonneg.mpr (hm i (hsub hi) a ha' (ha i hi).le),
        sub_le_sub (hw i (hsub hi)).2 le_rfl⟩)
      (fun i hi j hj hij => sub_le_sub (hm i (hsub hi) j (hsub hj) hij) le_rfl)
      (fun t ht => hz t (ht.trans hsub))
    have h₂ : ‖(w a : ℂ) * ∑ i ∈ insert a s, z i‖ ≤ w a * B := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hwa.1]
      exact mul_le_mul_of_nonneg_left (hz _ (by exact subset_rfl) hc) hwa.1
    have he : (∑ i ∈ insert a s, (w i : ℂ) * z i) =
        (∑ i ∈ s, ((w i - w a : ℝ) : ℂ) * z i) + (w a : ℂ) * ∑ i ∈ insert a s, z i := by
      rw [sum_insert hn, sum_insert hn]
      simp only [Complex.ofReal_sub, sub_mul, sum_sub_distrib, mul_add, mul_sum]
      ring
    rw [he]
    exact (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

/-- The dual scale and the differencing length on the middle interval. -/
def dualLength (T p m : ℝ) := T ^ (p-m)
def dualShift (T p m : ℝ) := T ^ ((3*p-4*m)/7)

theorem dual_bound {T p m X : ℝ} (ht : 1 ≤ T)
    (h₁ : 4*m ≤ 3*p) (h₂ : 5*p ≤ 9*m)
    (hx : T^(p+m) ≤ X) (hX : X ≤ 2*T^(p+m))
    (b : ℝ) {s : Finset ℤ} (hc : Consecutive s)
    (hs : ∀ i ∈ s, dualLength T p m / 32 ≤ (i : ℝ) ∧ (i : ℝ) ≤ dualLength T p m) :
    ‖∑ i ∈ s, e (Real.sqrt (X*i) - b*i)‖ ≤ 4000 * T ^ ((11*p - 10*m)/14) := by
  have ht' : 0 < T := by linarith
  let N := dualLength T p m
  let R := dualShift T p m
  have hn : 1 ≤ N := Real.one_le_rpow ht (by linarith)
  have hr : 1 ≤ R := Real.one_le_rpow ht (by linarith)
  have hrn : R^4 ≤ N := by
    unfold R N dualLength dualShift
    rw [← Real.rpow_mul_natCast ht'.le]
    apply Real.rpow_le_rpow_of_exponent_le ht
    push_cast
    linarith
  have he : R^7 * Real.sqrt (T^(p+m)) = (Real.sqrt N)^7 := by
    unfold R N dualLength dualShift
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul ht'.le, ← Real.rpow_mul ht'.le,
      ← Real.rpow_mul_natCast ht'.le, ← Real.rpow_mul_natCast ht'.le, ← Real.rpow_add ht']
    congr 1
    push_cast
    ring
  have h := root_sum (by positivity : 0 < T^(p+m)) hx hX hn hr hrn he b hc hs
  have hid : R * (T ^ ((11*p-10*m)/14))^2 = N^2 := by
    unfold R N dualLength dualShift
    rw [← Real.rpow_mul_natCast ht'.le, ← Real.rpow_mul_natCast ht'.le, ← Real.rpow_add ht']
    congr 1
    push_cast
    ring
  apply le_of_sq_le_sq _ (by positivity)
  apply (mul_le_mul_iff_of_pos_left (by linarith : 0 < R)).mp
  refine h.trans ?_
  rw [mul_pow, ← mul_assoc, mul_comm R, mul_assoc, hid]
  gcongr
  norm_num

/-- The weight (f''(x_q))^(-1/2) at a saddle with f'(x_q) = -q. -/
def saddleWeight (X : ℝ) (q : ℤ) := X ^ (1/4 : ℝ) / (2 * (q : ℝ) ^ (3/4 : ℝ))

theorem saddleWeight_le {T p m X : ℝ} (ht : 1 ≤ T)
    (hx : T^(p+m) ≤ X) (hX : X ≤ 2*T^(p+m))
    (i : ℤ) (hi : dualLength T p m / 32 ≤ (i : ℝ)) :
    saddleWeight X i ≤ 32 * T ^ (m-p/2) := by
  have ht' : 0 < T := by linarith
  have hu : 0 < T^(p+m) := by positivity
  have hp : 0 < X := hu.trans_le hx
  have hn : 0 < dualLength T p m := by unfold dualLength; positivity
  have hi' : 0 < (i : ℝ) := (by positivity : 0 < dualLength T p m / 32).trans_le hi
  have h₁ : X ^ (1/4 : ℝ) ≤ 2 * (T ^ (p+m)) ^ (1/4 : ℝ) := by
    refine (Real.rpow_le_rpow hp.le hX (by norm_num : (0:ℝ) ≤ 1/4)).trans ?_
    rw [Real.mul_rpow (by norm_num) hu.le]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_self_of_one_le (by norm_num) (by norm_num)) (by positivity)
  have h₂ : (dualLength T p m) ^ (3/4 : ℝ) ≤ 32 * (i : ℝ) ^ (3/4 : ℝ) := by
    refine (Real.rpow_le_rpow hn.le (by linarith : dualLength T p m ≤ 32*i)
      (by norm_num : (0:ℝ) ≤ 3/4)).trans ?_
    rw [Real.mul_rpow (by norm_num) hi'.le]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_self_of_one_le (by norm_num) (by norm_num)) (by positivity)
  have he : (T ^ (p+m)) ^ (1/4 : ℝ) =
      T ^ (m-p/2) * (dualLength T p m) ^ (3/4 : ℝ) := by
    unfold dualLength
    rw [← Real.rpow_mul ht'.le, ← Real.rpow_mul ht'.le, ← Real.rpow_add ht']
    congr 1
    ring
  unfold saddleWeight
  apply (div_le_iff₀ (by positivity)).mpr
  rw [he] at h₁
  linarith only [h₁, mul_le_mul_of_nonneg_left h₂ (show 0 ≤ T ^ (m-p/2) by positivity)]

theorem dual_weighted {T p m X : ℝ} (ht : 1 ≤ T)
    (h₁ : 4*m ≤ 3*p) (h₂ : 5*p ≤ 9*m)
    (hx : T^(p+m) ≤ X) (hX : X ≤ 2*T^(p+m))
    (b : ℝ) {s : Finset ℤ} (hc : Consecutive s)
    (hs : ∀ i ∈ s, dualLength T p m / 32 ≤ (i : ℝ) ∧ (i : ℝ) ≤ dualLength T p m) :
    ‖∑ i ∈ s, (saddleWeight X i : ℂ) * e (Real.sqrt (X*i) - b*i)‖ ≤
      128000 * T ^ (2*(p+m)/7) := by
  have ht' : 0 < T := by linarith
  have hu : 0 < T^(p+m) := by positivity
  have hp : 0 < X := hu.trans_le hx
  have hn : 0 < dualLength T p m := by unfold dualLength; positivity
  have hi' (i) (hi : i ∈ s) : 0 < (i : ℝ) :=
    (by positivity : 0 < dualLength T p m / 32).trans_le (hs i hi).1
  have hw (i) (hi : i ∈ s) : 0 ≤ saddleWeight X i ∧ saddleWeight X i ≤ 32 * T ^ (m-p/2) := by
    have := hi' i hi
    exact ⟨by unfold saddleWeight; positivity, saddleWeight_le ht hx hX i (hs i hi).1⟩
  have hm (i) (hi : i ∈ s) (j) (_ : j ∈ s) (hij : i ≤ j) : saddleWeight X j ≤ saddleWeight X i := by
    have := hi' i hi
    unfold saddleWeight
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    gcongr
  refine (abel s _ _ _ _ hc (by positivity) (by positivity) hw hm
    (fun t ht' htc => dual_bound ht h₁ h₂ hx hX b htc (fun i hi => hs i (ht' hi)))).trans_eq ?_
  rw [mul_mul_mul_comm, ← Real.rpow_add ht', show m-p/2+(11*p-10*m)/14 = 2*(p+m)/7 by ring]
  ring

end GaussCircle.SmallH
