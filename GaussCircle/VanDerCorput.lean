module

public import GaussCircle.Disk
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Discrete derivative tests. We use differences between successive
integer arguments, so that no smooth continuation of a phase is needed. -/
@[expose] public noncomputable section
namespace GaussCircle.VanDerCorput

open Finset

/-- A (possibly empty) interval of integer summation. -/
def Consecutive (s : Finset ℤ) : Prop :=
  ∀ ⦃i j k : ℤ⦄, i ∈ s → k ∈ s → i ≤ j → j ≤ k → j ∈ s

def step (f : ℤ → ℝ) (i : ℤ) : ℝ := f (i+1) - f i

theorem e_add (x y : ℝ) : e (x+y) = e x * e y := by
  simp [e, mul_add, Complex.exp_add]

theorem e_int (n : ℤ) : e n = 1 := by
  unfold e
  rw [Complex.ofReal_intCast, mul_comm, Complex.exp_int_mul_two_pi_mul_I]

theorem e_as_exp (x : ℝ) : e x = Complex.exp (Complex.I * ↑(2*Real.pi*x)) := by
  unfold e
  push_cast
  congr 1
  ring

@[simp] theorem norm_e (x : ℝ) : ‖e x‖ = 1 := by
  rw [e_as_exp, Complex.norm_exp_I_mul_ofReal]

theorem norm_sum_e_le (s : Finset ℤ) (f : ℤ → ℝ) :
    ‖∑ i ∈ s, e (f i)‖ ≤ (s.card : ℝ) := by
  simpa using norm_sum_le s (fun i => e (f i))

theorem e_chord {x : ℝ} (hx : |x| ≤ 1/2) : 4 * |x| ≤ ‖e x - 1‖ := by
  have hp := Real.pi_pos
  have hx' : |Real.pi*x| ≤ Real.pi/2 := by
    rw [abs_mul, abs_of_pos hp]
    nlinarith
  have h := Real.mul_abs_le_abs_sin hx'
  rw [abs_mul, abs_of_pos hp, ← mul_assoc, div_mul_cancel₀ _ hp.ne'] at h
  rw [e_as_exp, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul,
    abs_of_pos (by norm_num : (0:ℝ) < 2), show 2*Real.pi*x/2 = Real.pi*x by ring]
  linarith

theorem e_lipschitz (x y : ℝ) : ‖e y - e x‖ ≤ 8 * |y-x| := by
  rw [show e y - e x = (e (y-x) - 1)*e x by
    rw [sub_mul, one_mul, ← e_add, sub_add_cancel], norm_mul, norm_e, mul_one, e_as_exp]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 2*Real.pi)]
  exact mul_le_mul_of_nonneg_right (by linarith [Real.pi_le_four]) (abs_nonneg _)

private def coeff (x : ℝ) := (e x - 1)⁻¹

private theorem coeff_variation {x y : ℝ} (hx : |x| ≤ 1/2) (hy : |y| ≤ 1/2)
    (hxy : x ≤ y) (hs : 0 < x*y) : ‖coeff x - coeff y‖ ≤ x⁻¹ - y⁻¹ := by
  have nx : x ≠ 0 := left_ne_zero_of_mul hs.ne'
  have ny : y ≠ 0 := right_ne_zero_of_mul hs.ne'
  have ax := e_chord hx
  have ay := e_chord hy
  have bx : 0 < ‖e x - 1‖ := lt_of_lt_of_le (by positivity) ax
  have by' : 0 < ‖e y - 1‖ := lt_of_lt_of_le (by positivity) ay
  unfold coeff
  rw [inv_sub_inv (norm_pos_iff.mp bx) (norm_pos_iff.mp by'), sub_sub_sub_cancel_right,
    norm_div, norm_mul, inv_sub_inv nx ny]
  apply (div_le_div_iff₀ (by positivity) hs).mpr
  have h₁ := e_lipschitz x y
  rw [abs_of_nonneg (sub_nonneg.mpr hxy)] at h₁
  have h₂ : 8 * (x*y) ≤ ‖e x - 1‖ * ‖e y - 1‖ := by
    refine le_trans ?_ (mul_le_mul ax ay (by positivity) bx.le)
    rw [show 4 * |x| * (4 * |y|) = 16 * |x*y| by rw [abs_mul]; ring, abs_of_pos hs]
    linarith
  nlinarith only [mul_le_mul_of_nonneg_right h₁ hs.le,
    mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hxy)]

/-- Abel summation, keeping the moving endpoint in the induction invariant. -/
private theorem telescope (s : Finset ℤ) (z D : ℤ → ℂ) (V : ℤ → ℝ) (B : ℝ)
    (hc : Consecutive s) (hz : ∀ i, ‖z i‖ = 1)
    (hd : ∀ i ∈ s, z i = (z (i+1) - z i) * D i)
    (hb : ∀ i ∈ s, ‖D i‖ ≤ B ∧ |V i| ≤ B)
    (hv : ∀ i ∈ s, ∀ j ∈ s, i ≤ j → ‖D i - D j‖ ≤ V j - V i)
    (m : ℤ) (hm : m ∈ s) (ht : ∀ i ∈ s, i ≤ m) :
    ‖(∑ i ∈ s, z i) - z (m+1)*D m‖ ≤ 2*B + V m := by
  induction s using Finset.induction_on_max generalizing m with
  | empty => simp at hm
  | insert a s ha ih =>
    have hmem := mem_insert_self a s
    have he : m = a := le_antisymm
      (by rcases mem_insert.mp hm with rfl | h; exact le_rfl; exact (ha _ h).le) (ht _ hmem)
    subst m
    have hn : a ∉ s := fun h => (ha a h).false
    rw [sum_insert hn, show z a + (∑ i ∈ s, z i) - z (a+1)*D a =
      (∑ i ∈ s, z i) - z a * D a by linear_combination (hd a hmem)]
    rcases s.eq_empty_or_nonempty with rfl | hs
    · rw [sum_empty, zero_sub, norm_neg, norm_mul, hz, one_mul]
      linarith [(hb a hmem).1, (abs_le.mp (hb a hmem).2).1]
    have hsub : s ⊆ insert a s := subset_insert _ _
    let b := s.max' hs
    have hbs : b ∈ s := max'_mem _ _
    have htop : ∀ i ∈ s, i ≤ b := fun i hi => le_max' _ i hi
    have hc' : Consecutive s := by
      intro i j k hi hk hij hjk
      exact (mem_insert.mp (hc (hsub hi) (hsub hk) hij hjk)).resolve_left (hjk.trans_lt (ha k hk)).ne
    have hba : b + 1 = a := by
      have hlt := ha b hbs
      by_contra hh
      have h := (mem_insert.mp (hc (hsub hbs) hmem (by omega : b ≤ b+1) (by omega))).resolve_left hh
      have := htop _ h
      omega
    have hind := ih hc' (fun i hi => hd i (hsub hi)) (fun i hi => hb i (hsub hi))
      (fun i hi j hj => hv i (hsub hi) j (hsub hj)) b hbs htop
    rw [hba] at hind
    rw [show (∑ i ∈ s, z i) - z a * D a =
        ((∑ i ∈ s, z i) - z a * D b) + z a * (D b - D a) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, hz, one_mul]
    linarith [hv b (hsub hbs) a hmem (ha _ hbs).le]

/-- First difference test on one side of an integer. Across the interval,
the steps increase and stay at distance between δ and 1/2 from k. -/
theorem first_derivative (s : Finset ℤ) (hc : Consecutive s) (f : ℤ → ℝ) (k : ℤ)
    {δ : ℝ} (hδ : 0 < δ)
    (hm : ∀ i ∈ s, ∀ j ∈ s, i ≤ j → step f i ≤ step f j)
    (hs : (∀ i ∈ s, δ ≤ step f i - k ∧ step f i - k ≤ 1/2) ∨
      (∀ i ∈ s, -(1/2) ≤ step f i - k ∧ step f i - k ≤ -δ)) :
    ‖∑ i ∈ s, e (f i)‖ ≤ 4 * δ⁻¹ := by
  rcases s.eq_empty_or_nonempty with rfl | hn
  · simp only [sum_empty, norm_zero]; positivity
  let x := fun i => step f i - k
  have hx (i) (hi : i ∈ s) : δ ≤ |x i| ∧ |x i| ≤ 1/2 := by
    dsimp only [x]
    rcases hs with h | h
    · rw [abs_of_pos (hδ.trans_le (h i hi).1)]
      exact h i hi
    · rw [abs_of_neg (by linarith [(h i hi).2] : step f i - k < 0)]
      constructor <;> linarith [(h i hi).1, (h i hi).2]
  have hch (i) (hi : i ∈ s) : δ ≤ ‖e (x i) - 1‖ := by
    linarith [(hx i hi).1, e_chord (hx i hi).2]
  let D := fun i => coeff (x i)
  let V := fun i => -(x i)⁻¹
  have hb (i) (hi : i ∈ s) : ‖D i‖ ≤ δ⁻¹ ∧ |V i| ≤ δ⁻¹ := by
    dsimp only [D, coeff, V]
    rw [norm_inv, abs_neg, abs_inv]
    exact ⟨inv_anti₀ hδ (hch i hi), inv_anti₀ hδ (hx i hi).1⟩
  have hd (i) (hi : i ∈ s) : e (f i) = (e (f (i+1)) - e (f i)) * D i := by
    have hnz := norm_pos_iff.mp (hδ.trans_le (hch i hi))
    have he : e (f (i+1)) = e (f i) * e (x i) := by
      rw [← e_add, show f i + x i = f (i+1) + ↑(-k) by dsimp [x, step]; push_cast; ring,
        e_add, e_int, mul_one]
    dsimp only [D, coeff]
    rw [he, ← mul_sub_one, mul_inv_cancel_right₀ hnz]
  have hv (i) (hi : i ∈ s) (j) (hj : j ∈ s) (hij : i ≤ j) :
      ‖D i - D j‖ ≤ V j - V i := by
    dsimp only [V]
    rw [neg_sub_neg]
    apply coeff_variation (hx i hi).2 (hx j hj).2 (sub_le_sub (hm i hi j hj hij) le_rfl)
    dsimp only [x]
    rcases hs with h | h
    · exact mul_pos (hδ.trans_le (h i hi).1) (hδ.trans_le (h j hj).1)
    · exact mul_pos_of_neg_of_neg (by linarith [(h i hi).2]) (by linarith [(h j hj).2])
  let m := s.max' hn
  have ht : m ∈ s := max'_mem _ _
  have ht' := telescope s (fun i => e (f i)) D V δ⁻¹ hc (fun i => norm_e _) hd hb hv
    m ht (fun i hi => le_max' _ _ hi)
  refine (norm_le_norm_sub_add _ (e (f (m+1))*D m)).trans ?_
  rw [norm_mul, norm_e, one_mul]
  linarith [(hb m ht).1, (abs_le.mp (hb m ht).2).2]

end GaussCircle.VanDerCorput
