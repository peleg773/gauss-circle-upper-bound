module

public import GaussCircle.Dual.Poisson.ReciprocalMode
public import GaussCircle.Dual.Poisson.Translated

/-! A sharp reciprocal transformation on the closed integer interval.
The endpoint errors are summed before taking out a common factor. -/
set_option maxHeartbeats 1000000
@[expose] public noncomputable section
namespace GaussCircle.Dual.Poisson
open Finset Pair.High VanDerCorput

theorem reciprocal_integrals {a b A W U : ℝ} (ha : 0<a) (hab : a≤b) (hba : b≤3*a)
    (hA : 0<A) (hw : 1 ≤ W) (hg : Real.sqrt (b^3/A) ≤ W)
    (hu : 1 ≤ U) (hU : A/a^2 ≤ U) (w : ℝ) :
    ‖(∑ q ∈ Icc (-1:ℤ) (⌈U⌉+1), e (-w*q) * (∫ t in a..b, e (A/t+(q:ℝ)*t))) -
      ∑ q ∈ Icc ⌈A/b^2⌉ ⌊A/a^2⌋, e (-w*q) * reciprocalSaddleTerm A q‖ ≤
      5000*(W+Real.log (2+U)) := by
  have hb := ha.trans_le hab
  let S := Icc (-1:ℤ) (⌈U⌉+1)
  let F (q : ℤ) := if A/b^2≤q ∧ (q:ℝ)≤A/a^2 then reciprocalSaddleTerm A q else 0
  have hp : 0 < A/b^2 := by positivity
  have hsub : A/b^2 ≤ A/a^2 := by gcongr
  have clip : (S.filter fun q : ℤ => A/b^2≤q ∧ (q:ℝ)≤A/a^2) =
      Icc ⌈A/b^2⌉ ⌊A/a^2⌋ := by
    ext q
    simp only [S,mem_filter,mem_Icc,Int.ceil_le,Int.le_floor]
    refine ⟨And.right, fun h => ⟨⟨?_,?_⟩,h⟩⟩
    · have : 0 < q := by exact_mod_cast hp.trans_le h.1
      omega
    · have : (q:ℝ) ≤ (⌈U⌉:ℝ) := h.2.trans (hU.trans (Int.le_ceil U))
      have : q ≤ ⌈U⌉ := by exact_mod_cast this
      omega
  have he : (∑ q ∈ S, e (-w*q)*F q) =
      ∑ q ∈ Icc ⌈A/b^2⌉ ⌊A/a^2⌋, e (-w*q)*reciprocalSaddleTerm A q := by
    rw [← clip, sum_filter]
    simp only [F,mul_ite,mul_zero]
  rw [← he, ← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ q ∈ S, 25*(endpoint W (A/a^2-q)+endpoint W (A/b^2-q)) := by
      apply sum_le_sum
      intro q _
      rw [← mul_sub,norm_mul,norm_e,one_mul]
      exact reciprocal_mode ha hab hba hA hw hg q
    _ ≤ _ := by
      rw [← mul_sum,sum_add_distrib]
      have ha' := endpoint_sum hu hw (hp.le.trans hsub) hU
      have hb' := endpoint_sum hu hw hp.le (hsub.trans hU)
      exact (mul_le_mul_of_nonneg_left (add_le_add ha' hb') (by norm_num : (0:ℝ) ≤ 25)).trans_eq
        (by ring)

/-- The shifted van der Corput formula with full endpoint terms. The
bound also holds for a singleton, when the integral vanishes. -/
theorem shifted {a b : ℤ} {A w W U : ℝ} (hab : a ≤ b) (ha : 0 < (a:ℝ)+w)
    (hba : (b:ℝ)+w ≤ 3*((a:ℝ)+w)) (hA : 0<A)
    (hw : 1 ≤ W) (hg : Real.sqrt (((b:ℝ)+w)^3/A) ≤ W)
    (hu : 1 ≤ U) (hU : A/((a:ℝ)+w)^2 ≤ U) :
    ‖(∑ n ∈ Icc a b, e (A/((n:ℝ)+w))) -
      ∑ q ∈ Icc ⌈A/((b:ℝ)+w)^2⌉ ⌊A/((a:ℝ)+w)^2⌋, e (-w*q)*reciprocalSaddleTerm A q‖ ≤
      5100*(W+Real.log (2+U)) := by
  have hl := Real.log_nonneg (show 1 ≤ 2+U by linarith)
  have h₁ :
      ‖(∑ n ∈ Ioc a b, e (A/((n:ℝ)+w))) -
        ∑ q ∈ Icc (-1:ℤ) (⌈U⌉+1), e (-w*q) *
          (∫ t in ((a:ℝ)+w)..((b:ℝ)+w), e (A/t+(q:ℝ)*t))‖ ≤
        64*(1+Real.log (2+U)) := by
    rcases hab.eq_or_lt with rfl|hlt
    · simp only [Ioc_self,sum_empty, intervalIntegral.integral_same,mul_zero,sum_const_zero,
        sub_zero,norm_zero]
      positivity
    · exact translated hlt ha hA hU
  have h₂ := reciprocal_integrals ha (by gcongr : (a:ℝ)+w ≤ (b:ℝ)+w) hba hA hw hg hu hU w
  have h₃ := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h₁ h₂)
  have hi : Icc a b = insert a (Ioc a b) := by
    ext n
    simp only [mem_Icc,mem_insert,mem_Ioc]
    omega
  rw [hi,sum_insert (by simp),add_sub_assoc]
  apply (norm_add_le _ _).trans
  rw [norm_e]
  linarith only [h₃,hw,hl]

end GaussCircle.Dual.Poisson
