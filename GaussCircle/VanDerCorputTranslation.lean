module

public import GaussCircle.VanDerCorputSecond
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! A first derivative transformation near frequency zero. For
monotone, small phase increments, linear interpolation between adjacent
phase values changes the exponential sum by only an absolute constant.
We use an integral quotient to remove the singularity at increment zero. -/
@[expose] public noncomputable section
namespace GaussCircle.VanDerCorput

open Finset intervalIntegral

theorem e_continuous : Continuous e := by
  unfold e
  fun_prop

private def J (a t : ℝ) : ℂ := ∫ x in (0:ℝ)..t, e (x*a)

private theorem J_shift (a t : ℝ) :
    J a t * (e a - 1) = (e (t*a) - 1) * J a 1 := by
  let f := fun x : ℝ => e (x*a)
  have hi (u v : ℝ) : IntervalIntegrable f MeasureTheory.volume u v :=
    (e_continuous.comp (continuous_id.mul continuous_const)).intervalIntegrable _ _
  have h (u v : ℝ) : J a u + e (u*a) * J a v = J a (v+u) := by
    have he := integral_comp_add_right (a := 0) (b := v) f u
    rw [zero_add] at he
    have ht : e (u*a) * J a v = ∫ x in u..(v+u), f x := by
      unfold J
      rw [← integral_const_mul, ← he]
      refine integral_congr fun x _ => ?_
      unfold f
      rw [← e_add, add_mul, add_comm]
    rw [ht]
    exact integral_add_adjacent_intervals (hi 0 u) (hi u (v+u))
  have h₁ := h 1 t
  have h₂ := h t 1
  rw [one_mul, add_comm t] at h₁
  linear_combination h₁ - h₂

private theorem J_bound (a : ℝ) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) : ‖J a t‖ ≤ 1 := by
  unfold J
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := 1) (fun x _ => (norm_e _).le)).trans ?_
  rw [sub_zero, abs_of_nonneg ht.1, one_mul]
  exact ht.2

private theorem J_diff (a b : ℝ) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ‖J a t - J b t‖ ≤ 8 * |a-b| := by
  have hi (u : ℝ) : IntervalIntegrable (fun x => e (x*u)) MeasureTheory.volume 0 t :=
    (e_continuous.comp (continuous_id.mul continuous_const)).intervalIntegrable _ _
  unfold J
  rw [← integral_sub (hi a) (hi b)]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 8*|a-b|) ?_).trans ?_
  · intro x hx
    rw [Set.uIoc_of_le ht.1] at hx
    refine (e_lipschitz _ _).trans ?_
    rw [← mul_sub, abs_mul, abs_of_pos hx.1]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg _) (hx.2.trans ht.2))
      (by norm_num)
  · rw [sub_zero, abs_of_nonneg ht.1]
    exact mul_le_of_le_one_right (by positivity) ht.2

private theorem J_lower {a : ℝ} (ha : |a| ≤ 1/16) : 1/2 ≤ ‖J a 1‖ := by
  have h := J_diff 0 a (t := 1) ⟨zero_le_one, le_rfl⟩
  rw [zero_sub, abs_neg] at h
  have h₁ : J 0 1 = 1 := by simp [J,e]
  have h₂ := norm_le_norm_sub_add (J 0 1) (J a 1)
  rw [h₁, norm_one] at h₂
  rw [h₁] at h
  linarith

private def ratio (a t : ℝ) : ℂ := J a t / J a 1

private theorem ratio_bound {a t : ℝ} (ha : |a| ≤ 1/16) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ‖ratio a t‖ ≤ 2 := by
  unfold ratio
  rw [norm_div, div_le_iff₀ (by linarith [J_lower ha])]
  linarith [J_lower ha, J_bound a ht]

private theorem ratio_diff {a b t : ℝ} (ha : |a| ≤ 1/16) (hb : |b| ≤ 1/16)
    (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ‖ratio a t - ratio b t‖ ≤ 48 * |a-b| := by
  have na : J a 1 ≠ 0 := norm_pos_iff.mp (by linarith [J_lower ha])
  have nb : J b 1 ≠ 0 := norm_pos_iff.mp (by linarith [J_lower hb])
  have he : (ratio a t - ratio b t) * J a 1 =
      J a t - J b t - ratio b t * (J a 1 - J b 1) := by
    unfold ratio
    field_simp
    ring
  have h := norm_sub_le (J a t - J b t) (ratio b t * (J a 1 - J b 1))
  rw [← he, norm_mul, norm_mul] at h
  have h₁ := mul_le_mul (ratio_bound hb ht) (J_diff a b (t := 1) ⟨zero_le_one, le_rfl⟩)
    (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 2)
  linarith only [h, h₁, J_diff a b ht, mul_le_mul_of_nonneg_left (J_lower ha)
    (norm_nonneg (ratio a t - ratio b t))]

private theorem ratio_mul {a : ℝ} (ha : |a| ≤ 1/16) (t : ℝ) :
    (e a - 1) * ratio a t = e (t*a) - 1 := by
  have na : J a 1 ≠ 0 := norm_pos_iff.mp (by linarith [J_lower ha])
  rw [ratio, ← mul_div_assoc, div_eq_iff na, mul_comm]
  exact J_shift a t

private theorem lin_aux (s : Finset ℤ) (f : ℤ → ℝ) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hc : Consecutive s) (hs : ∀ i ∈ s, |step f i| ≤ 1/16)
    (hm : ∀ i ∈ s, ∀ j ∈ s, i ≤ j → step f i ≤ step f j)
    (m : ℤ) (hmem : m ∈ s) (hmax : ∀ i ∈ s, i ≤ m) :
    ‖(∑ i ∈ s, (e (f i + t * step f i) - e (f i))) -
      e (f (m+1)) * ratio (step f m) t‖ ≤ 5 + 48 * step f m := by
  let z := fun i => e (f i)
  let D := fun i => ratio (step f i) t
  let w := fun i => e (f i + t * step f i) - e (f i)
  change ‖(∑ i ∈ s, w i) - z (m+1)*D m‖ ≤ _
  induction s using Finset.induction_on_max generalizing m with
  | empty => simp at hmem
  | insert a s ha ih =>
    have hi := mem_insert_self a s
    have he : m = a := le_antisymm
      (by rcases mem_insert.mp hmem with rfl | h; exact le_rfl; exact (ha _ h).le) (hmax _ hi)
    subst m
    have hn : a ∉ s := fun h => (ha a h).false
    have hd : w a = (z (a+1) - z a)*D a := by
      have he' : z (a+1) = z a * e (step f a) := by
        unfold z step
        rw [← e_add, add_sub_cancel]
      rw [he', ← mul_sub_one, mul_assoc, show (e (step f a)-1)*D a = _ from ratio_mul (hs a hi) t]
      unfold w z
      rw [e_add, mul_sub_one]
    rw [sum_insert hn, hd, show (z (a+1) - z a)*D a + (∑ i ∈ s, w i) - z (a+1)*D a =
      (∑ i ∈ s, w i) - z a * D a by ring]
    have hz : ‖z a‖ = 1 := norm_e _
    rcases s.eq_empty_or_nonempty with rfl | hne
    · rw [sum_empty, zero_sub, norm_neg, norm_mul, hz, one_mul]
      unfold D
      linarith [ratio_bound (hs a hi) ht, (abs_le.mp (hs a hi)).1]
    have hsub : s ⊆ insert a s := subset_insert _ _
    let b := s.max' hne
    have hbs : b ∈ s := max'_mem _ _
    have htop : ∀ i ∈ s, i ≤ b := fun i hi => le_max' _ i hi
    have hc' : Consecutive s := by
      intro i j k hi hk hij hjk
      exact (mem_insert.mp (hc (hsub hi) (hsub hk) hij hjk)).resolve_left (hjk.trans_lt (ha k hk)).ne
    have hba : b + 1 = a := by
      have hlt := ha b hbs
      by_contra hh
      have h := (mem_insert.mp (hc (hsub hbs) hi (by omega : b ≤ b+1) (by omega))).resolve_left hh
      have := htop _ h
      omega
    have hind := ih hc' (fun i hi => hs i (hsub hi))
      (fun i hi j hj => hm i (hsub hi) j (hsub hj)) b hbs htop
    rw [hba] at hind
    rw [show (∑ i ∈ s, w i) - z a * D a =
        ((∑ i ∈ s, w i) - z a * D b) + z a * (D b - D a) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, hz, one_mul]
    have hb : ‖D b - D a‖ ≤ 48 * |step f b - step f a| :=
      ratio_diff (hs b (hsub hbs)) (hs a hi) ht
    rw [abs_of_nonpos (sub_nonpos.mpr (hm b (hsub hbs) a hi (ha b hbs).le))] at hb
    linarith

theorem interpolation (s : Finset ℤ) (f : ℤ → ℝ) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hc : Consecutive s) (hs : ∀ i ∈ s, |step f i| ≤ 1/16)
    (hm : ∀ i ∈ s, ∀ j ∈ s, i ≤ j → step f i ≤ step f j) :
    ‖(∑ i ∈ s, e (f i + t * step f i)) - ∑ i ∈ s, e (f i)‖ ≤ 10 := by
  rcases s.eq_empty_or_nonempty with rfl | hn
  · simp
  let m := s.max' hn
  have hmem : m ∈ s := max'_mem _ _
  have h := lin_aux s f ht hc hs hm m hmem (fun i hi => le_max' _ _ hi)
  rw [← sum_sub_distrib]
  refine (norm_le_norm_sub_add _ (e (f (m+1)) * ratio (step f m) t)).trans ?_
  rw [norm_mul, norm_e, one_mul]
  linarith [ratio_bound (hs m hmem) ht, (abs_le.mp (hs m hmem)).2]

end GaussCircle.VanDerCorput
