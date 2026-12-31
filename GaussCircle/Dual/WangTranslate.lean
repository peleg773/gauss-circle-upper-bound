module

public import GaussCircle.Dual.WangSlice
public import GaussCircle.WhitneyGrid

/-! Translate a short block of frequencies to the initial interval. The
constant phase drops out of the norm and the other five coefficients
change by a triangular map. -/
set_option maxHeartbeats 1000000
@[expose] public noncomputable section
namespace GaussCircle.Dual.Wang
open MeasureTheory Set Sieve Sieve.Separation.Whitney

private def evalFive (x : Five) (t : ℝ) := ∑ i, x i * t^(i.val+1)

private def shiftFive (a : ℝ) (x : Five) : Five :=
  ![x 0 + (2*a*x 1 + 3*a^2*x 2 + 4*a^3*x 3 + 5*a^4*x 4),
    x 1 + (3*a*x 2 + 6*a^2*x 3 + 10*a^3*x 4),
    x 2 + (4*a*x 3 + 10*a^2*x 4),
    x 3 + 5*a*x 4,
    x 4]

private theorem shiftFive_continuous (a : ℝ) : Continuous (shiftFive a) := by
  apply continuous_pi
  intro i
  fin_cases i <;> norm_num [shiftFive] <;> fun_prop

private theorem shiftFive_triangular (a : ℝ) (i : Fin 5)
    (x y : Five) (h : ∀ j : Fin 5, i < j → x j = y j) :
    shiftFive a x i - x i = shiftFive a y i - y i := by
  fin_cases i <;> norm_num [shiftFive, add_sub_cancel_left]
  · rw [h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide)]
  · rw [h 2 (by decide), h 3 (by decide), h 4 (by decide)]
  · rw [h 3 (by decide), h 4 (by decide)]
  · simp [h 4 (by decide)]

private theorem evalFive_add (x : Five) (a t : ℝ) :
    evalFive x (a+t) = evalFive x a + evalFive (shiftFive a x) t := by
  norm_num [evalFive, Fin.sum_univ_succ, shiftFive]
  ring

private theorem translate_term {J : ℕ} (b : Fin J → ℂ) (z : ℝ) (x : Five) (k : Fin J)
    (a t : ℝ) (ht : ((k.val+1 : ℕ):ℝ) = a+t) :
    b k * wave (k.val+1) (join (z,x)) =
      e (evalFive x a) * (twist b z k * e (evalFive (shiftFive a x) t)) := by
  have he (u v : ℝ) : e (u+v) = e u * e v := by simp [e, mul_add, Complex.exp_add]
  rw [wave, phase, Fin.sum_univ_castSucc, join_last]
  simp only [join_cast, Fin.val_castSucc, Fin.val_last]
  change b k * e (evalFive x ((k.val+1 : ℕ):ℝ) + z * ((k.val+1 : ℕ):ℝ)^6) = _
  have hp := congrArg (evalFive x) ht
  rw [he, hp, evalFive_add, he, twist]
  ring

/-- Translate the least occupied frequency to one, padding the gaps with zeros. -/
theorem translate_factor {J M : ℕ} {r : ℝ} (S : Finset (Fin J)) (hS : Fits S r)
    (len : (J:ℝ)*r + 1 ≤ M) (b : Fin J → ℂ) (hb : ∀ k, ‖b k‖ ≤ 1) (z : ℝ) :
    ∃ (c : Fin M → ℂ) (F : Five → Five), (∀ k, ‖c k‖ ≤ 1) ∧ Continuous F ∧
      (∀ x, F x 4 = x 4) ∧
      (∀ i : Fin 5, i.val < 4 → ∀ x y : Five, (∀ j : Fin 5, i < j → x j = y j) →
        F x i - x i = F y i - y i) ∧
      ∀ x : Five, ‖∑ k ∈ S, b k * wave (k.val+1) (join (z,x))‖ = ‖weyl5 M c (F x)‖ := by
  rcases S.eq_empty_or_nonempty with rfl | hs
  · refine ⟨0, id, by simp, continuous_id, fun _ => rfl, ?_, ?_⟩
    · simp
    · simp [weyl5]
  let m := S.min' hs
  have hm : m ∈ S := S.min'_mem hs
  have lower (k : S) : m.val ≤ k.val.val := S.min'_le _ k.property
  have upper (k : S) : k.val.val - m.val < M := by
    have h := (abs_le.mp (hS.span k.property hm)).2
    have h' : (k.val.val:ℝ) < m.val + (M:ℝ) := by linarith only [h, len]
    have h'' : k.val.val < m.val + M := by exact_mod_cast h'
    have := lower k
    omega
  let f : S → Fin M := fun k => ⟨k.val.val - m.val, upper k⟩
  have add (k : S) : k.val.val = m.val + (f k).val := (Nat.add_sub_of_le (lower k)).symm
  have inj : Function.Injective f := by
    intro k l h
    apply Subtype.ext
    apply Fin.ext
    rw [add k, add l, h]
  let c : Fin M → ℂ := Function.extend f (fun k => twist b z k.val) 0
  have on_image (k : S) : c (f k) = twist b z k.val := inj.extend_apply _ _ _
  have off_image (j : Fin M) (hj : j ∉ Set.range f) : c j = 0 :=
    Function.extend_apply' _ _ j hj
  refine ⟨c, shiftFive m.val, ?_, shiftFive_continuous _, fun _ => rfl,
    fun i _ => shiftFive_triangular _ i, ?_⟩
  · intro j
    by_cases hj : j ∈ Set.range f
    · obtain ⟨k, rfl⟩ := hj
      rw [on_image]
      exact twist_norm hb z _
    · rw [off_image j hj]
      simp
  intro x
  have fact : ∑ k ∈ S, b k * wave (k.val+1) (join (z,x)) =
      e (evalFive x m.val) * weyl5 M c (shiftFive m.val x) := by
    rw [← Finset.sum_coe_sort, weyl5, Finset.mul_sum]
    refine Fintype.sum_of_injective f inj _ _ ?_ ?_
    · intro j hj
      rw [off_image j hj, zero_mul, mul_zero]
    · intro k
      rw [on_image]
      apply translate_term
      exact_mod_cast (show k.val.val + 1 = m.val + ((f k).val + 1) by rw [add k, Nat.add_assoc])
  have hn : ‖e (evalFive x m.val)‖ = 1 := by
    rw [e, Complex.norm_exp]
    simp
  rw [fact, norm_mul, hn, one_mul]

end GaussCircle.Dual.Wang
