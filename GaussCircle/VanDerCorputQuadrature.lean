module

public import GaussCircle.VanDerCorputTranslation

/-! Uniform quadrature at a quadratic saddle. Linear interpolation gives
an absolute error, even over a window with many oscillations. -/
@[expose] public noncomputable section
namespace GaussCircle.VanDerCorput
open Finset intervalIntegral

def quad (x W y : ℝ) := ((y-x)/W)^2 / 2
def fresnel (A : ℝ) := ∫ y in -A..A, e (y^2/2)

private theorem step_quad (x W : ℝ) (i : ℤ) :
    step (fun n => quad x W n) i = ((i : ℝ) - x + 1/2) / W^2 := by
  dsimp only [step, quad]
  push_cast
  ring

theorem quad_bound {W x : ℝ} (hW : 1 ≤ W)
    {s : Finset ℤ} (hc : Consecutive s)
    (hs : ∀ i ∈ s, |(i : ℝ) - x| ≤ W^2/64) :
    ‖∑ i ∈ s, e (quad x W i)‖ ≤ 33 * W := by
  have hw : 0 < W := by linarith
  refine (second_derivative s hc (fun i => quad x W i) (δ := W⁻¹) (A := 1)
    (by positivity) le_rfl (show 1 ≤ W^2 by nlinarith) ?_ ?_).trans_eq ?_
  · intro i hi j hj _
    linarith [(abs_le.mp (hs i hi)).1, (abs_le.mp (hs j hj)).2, sq_nonneg W]
  · intro i hi j hj _
    rw [step_quad, step_quad]
    constructor <;> apply le_of_eq <;> ring
  · field_simp
    ring

private theorem shift_quad {W x : ℝ} (hW : 8 ≤ W)
    {s : Finset ℤ} (hc : Consecutive s)
    (hs : ∀ i ∈ s, |(i : ℝ) - x| ≤ W^2/64)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ‖(∑ i ∈ s, e (quad x W (i+t))) - ∑ i ∈ s, e (quad x W i)‖ ≤ 14 := by
  let f := fun i : ℤ => quad x W i
  have hw : 0 < W := by linarith
  have hsq : 64 ≤ W^2 := by nlinarith
  have hcard : (s.card : ℝ) ≤ W^2 := by
    refine (card_le_of_span (by positivity : 0 ≤ W^2/32) ?_).trans (by linarith)
    intro i hi j hj _
    linarith [(abs_le.mp (hs i hi)).1, (abs_le.mp (hs j hj)).2]
  have hb (i) (hi : i ∈ s) : |step f i| ≤ 1/16 := by
    dsimp only [f]
    rw [step_quad, abs_div, abs_of_pos (sq_pos_of_pos hw), div_le_iff₀ (sq_pos_of_pos hw)]
    exact abs_le.mpr ⟨by linarith [(abs_le.mp (hs i hi)).1], by linarith [(abs_le.mp (hs i hi)).2]⟩
  have hm (i) (_ : i ∈ s) (j) (_ : j ∈ s) (hij : i ≤ j) : step f i ≤ step f j := by
    dsimp only [f]
    rw [step_quad, step_quad]
    gcongr
  have he (i : ℤ) :
      ‖e (quad x W (i+t)) - e (f i + t*step f i)‖ ≤ 4/W^2 := by
    refine (e_lipschitz _ _).trans ?_
    rw [show quad x W (i+t) - (f i + t*step f i) = (t^2-t)/(2*W^2) by
      dsimp only [f]; rw [step_quad]; unfold quad; ring]
    rw [abs_div, abs_of_pos (by positivity : 0 < 2*W^2)]
    have ht' : |t^2-t| ≤ 1 := by
      rw [abs_le]
      constructor <;> nlinarith [ht.1, ht.2]
    calc
      _ ≤ 8 * (1/(2*W^2)) := by gcongr
      _ = _ := by ring
  have hd : ‖(∑ i ∈ s, e (quad x W (i+t))) - ∑ i ∈ s, e (f i + t*step f i)‖ ≤ 4 := by
    rw [← sum_sub_distrib]
    refine (norm_sum_le_of_le s (fun i _ => he i)).trans ?_
    rw [sum_const, nsmul_eq_mul, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith
  exact (norm_sub_le_norm_sub_add_norm_sub _ (∑ i ∈ s, e (f i + t*step f i)) _).trans
    ((add_le_add hd (interpolation s f ht hc hb hm)).trans_eq (by norm_num))

private theorem integral_cells {a b : ℤ} (hab : a ≤ b) (f : ℝ → ℂ) (hf : Continuous f) :
    (∫ t in (0:ℝ)..1, ∑ i ∈ Icc a b, f (i+t)) = ∫ y in (a : ℝ)..(b+1), f y := by
  rw [integral_finsetSum (f := fun i : ℤ => fun t : ℝ => f (i+t)) (fun i _ => (hf.comp (continuous_const.add continuous_id)).intervalIntegrable _ _)]
  have aux (n : ℕ) : (∑ i ∈ Icc a (a+n), ∫ t in (0:ℝ)..1, f (i+t)) =
      ∫ y in (a : ℝ)..((a+n : ℤ)+1), f y := by
    have he (i : ℤ) : (∫ t in (0:ℝ)..1, f (i+t)) = ∫ y in (i : ℝ)..(i+1), f y := by
      rw [integral_comp_add_left, add_zero]
    induction n with
    | zero => simp [he]
    | succ n ih =>
      have hi : Icc a (a+(n.succ : ℕ)) = insert (a+n+1) (Icc a (a+n)) := by
        ext i
        simp only [mem_insert, mem_Icc]
        omega
      rw [hi, sum_insert (by simp), add_comm, ih, he, Nat.cast_succ, ← add_assoc,
        Int.cast_add (a+(n:ℤ)) 1, Int.cast_one]
      exact integral_add_adjacent_intervals (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)
  have he : b = a + ((b-a).toNat : ℤ) := by omega
  convert aux (b-a).toNat using 1 <;> rw [← he]

theorem consecutive_Icc (a b : ℤ) : Consecutive (Icc a b) := by
  intro i j k hi hk hij hjk
  exact mem_Icc.mpr ⟨(mem_Icc.mp hi).1.trans hij, hjk.trans (mem_Icc.mp hk).2⟩

private theorem integral_quad {W x : ℝ} (hW : 8 ≤ W)
    {a b : ℤ} (hab : a ≤ b)
    (hs : ∀ i ∈ Icc a b, |(i : ℝ) - x| ≤ W^2/64) :
    ‖(∫ y in (a : ℝ)..(b+1), e (quad x W y)) - ∑ i ∈ Icc a b, e (quad x W i)‖ ≤ 14 := by
  let g := fun y => e (quad x W y)
  have hg : Continuous g := e_continuous.comp (by unfold quad; fun_prop)
  let S := ∑ i ∈ Icc a b, g i
  let F := fun t : ℝ => ∑ i ∈ Icc a b, g (i+t)
  have hf : Continuous F := continuous_finsetSum _ fun i _ =>
    hg.comp (continuous_const.add continuous_id)
  have hu : ‖∫ t in (0:ℝ)..1, F t - S‖ ≤ 14 * |(1:ℝ)-0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const ?_
    intro t ht
    rw [Set.uIoc_of_le zero_le_one] at ht
    exact shift_quad hW (consecutive_Icc _ _) hs ⟨ht.1.le,ht.2⟩
  rw [integral_sub (hf.intervalIntegrable _ _) intervalIntegrable_const,
    integral_const, sub_zero, one_smul, abs_one, mul_one] at hu
  unfold F at hu
  rw [integral_cells hab g hg] at hu
  exact hu

def fullWindow (x W A : ℝ) := Icc ⌈x-A*W⌉ ⌊x+A*W⌋

theorem mem_fullWindow {x W A : ℝ} {i : ℤ} :
    i ∈ fullWindow x W A ↔ |(i : ℝ)-x| ≤ A*W := by
  rw [fullWindow, mem_Icc, Int.ceil_le, Int.le_floor, abs_le]
  constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith

/-- The same complex Fresnel factor occurs for every x and W. -/
theorem quadrature (x : ℝ) {W A : ℝ} (hW : 8 ≤ W) (ha : 1 ≤ A*W) (hu : A ≤ W/64) :
    ‖(∑ i ∈ fullWindow x W A, e (quad x W i)) - (W : ℂ) * fresnel A‖ ≤ 16 := by
  have hw : 0 < W := by linarith
  let a := ⌈x-A*W⌉
  let b := ⌊x+A*W⌋
  let g := fun y => e (quad x W y)
  have hg : Continuous g := e_continuous.comp (by unfold quad; fun_prop)
  have h₁ : x - A*W ≤ a := Int.le_ceil _
  have h₂ : (a : ℝ) < x-A*W+1 := Int.ceil_lt_add_one _
  have h₃ : (b : ℝ) ≤ x + A*W := Int.floor_le _
  have h₄ : x+A*W < b+1 := Int.lt_floor_add_one _
  have hab : a ≤ b := by exact_mod_cast (show (a : ℝ) ≤ b by linarith)
  have hs (i) (hi : i ∈ Icc a b) : |(i : ℝ) - x| ≤ W^2/64 :=
    (mem_fullWindow.mp hi).trans (by nlinarith)
  have he : (∫ y in x-A*W..x+A*W, g y) = (W : ℂ) * fresnel A := by
    have he' := integral_comp_sub_right (a := x-A*W) (b := x+A*W)
      (fun u => e ((u / W)^2/2)) x
    change (∫ y in x-A*W..x+A*W, e (((y-x)/W)^2/2)) = _
    rw [he', integral_comp_div (fun u => e (u^2/2)) hw.ne',
      show (x-A*W-x)/W = -A by field_simp; ring,
      show (x+A*W-x)/W = A by field_simp; ring]
    rfl
  have hsmall (u v : ℝ) (hl : u ≤ v) (hr : v ≤ u+1) : ‖∫ y in u..v, g y‖ ≤ 1 := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1)
      (fun y _ => (norm_e _).le)).trans ?_
    rw [abs_of_nonneg (sub_nonneg.mpr hl)]
    linarith
  have hdiff : ‖(∫ y in (a : ℝ)..(b+1), g y) - ∫ y in x-A*W..x+A*W, g y‖ ≤ 2 := by
    have hi (u v) := hg.intervalIntegrable (μ := MeasureTheory.volume) u v
    have hq := integral_add_adjacent_intervals (hi (x-A*W) a) (hi a (b+1))
    have hr := integral_add_adjacent_intervals (hi (x-A*W) (x+A*W)) (hi (x+A*W) (b+1))
    rw [show (∫ y in (a : ℝ)..(b+1), g y) - (∫ y in x-A*W..x+A*W, g y) =
      (∫ y in x+A*W..(b+1), g y) - (∫ y in x-A*W..(a : ℝ), g y) by linear_combination hq - hr]
    exact (norm_sub_le _ _).trans ((add_le_add (hsmall _ _ h₄.le (by linarith))
      (hsmall _ _ h₁ h₂.le)).trans_eq (by norm_num))
  rw [he] at hdiff
  have hq := integral_quad hW hab hs
  rw [norm_sub_rev] at hq
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add hq hdiff).trans_eq (by norm_num))

end GaussCircle.VanDerCorput
