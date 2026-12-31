module

public import GaussCircle.CubicSieveCover

/-! Centred representatives for the first two coefficients and the
actual, unwrapped third coefficient of the dual cubic polynomial. -/
set_option maxHeartbeats 900000
@[expose] public noncomputable section
namespace GaussCircle.Cubic.Smoothing
open Finset CommonPrime

def point (x : Sieve.Point) : Point :=
  ![x 0 - round (x 0), x 1 - round (x 1), x 2]

theorem wave_point (T ω : ℝ) (s : ℕ × ℕ) (r : ℕ) :
    wave r (point (Dual.coeffs T ω s)) = osc (Dual.poly .three T ω s r) := by
  let x := Dual.coeffs T ω s
  let n := -(round (x 0) * (r:ℤ) + round (x 1) * (r:ℤ)^2)
  have he : phase r (point x) = Dual.poly .three T ω s r + (n:ℝ) := by
    rw [Dual.cubic_formula]
    norm_num [phase, point, Fin.sum_univ_succ, n, x, Dual.coeffs]
    ring
  rw [wave, ← Dual.osc_eq_e, he, osc_add, osc_int, mul_one]

theorem weyl_prefix (T ω : ℝ) (s : ℕ × ℕ) {j J : ℕ} (hj : j ≤ J) :
    weyl J (Dual.prefixWeight J j) (point (Dual.coeffs T ω s)) =
      ∑ r ∈ Icc 1 j, osc (Dual.poly .three T ω s r) := by
  let g (n : ℕ) := wave n (point (Dual.coeffs T ω s))
  have filt : (range J).filter (fun n => n < j) = range j := by
    ext n
    simp only [mem_filter, mem_range]
    omega
  have he : weyl J (Dual.prefixWeight J j) (point (Dual.coeffs T ω s)) =
      ∑ n ∈ range J, (if n < j then (1:ℂ) else 0) * g (n+1) :=
    Fin.sum_univ_eq_sum_range (fun n => (if n < j then (1:ℂ) else 0) * g (n+1)) J
  rw [he]
  simp only [ite_mul,one_mul,zero_mul,← sum_filter,filt,Dual.positive_shift_range]
  exact sum_congr rfl fun r _ => wave_point T ω s r

/-- Overlap implies (45). Only the quadratic coordinate acquires a winding
number, even for a cubic interval longer than a period. -/
theorem overlap_test {J : ℕ} (hj : 0 < J) {x y : Sieve.Point}
    (h : (box J (point x) ∩ box J (point y)).Nonempty) :
    dualTest (1/(J:ℝ)^2) (1/(J:ℝ)^3) x y := by
  obtain ⟨z,hx,hy⟩ := h
  have hit (i : Fin 3) : |point x i - point y i| ≤ 1/(J:ℝ)^(i.val+1) := by
    apply (abs_sub_le _ (z i) _).trans
    rw [abs_sub_comm (point x i)]
    apply (add_le_add (mem_box.mp hx i) (mem_box.mp hy i)).trans
    unfold width
    field_simp
    norm_num
  refine ⟨⟨round (x 1) - round (y 1), ?_⟩, hit 2⟩
  push_cast
  rw [show x 1 - y 1 - (↑(round (x 1)) - ↑(round (y 1))) = point x 1 - point y 1 by
    norm_num [point]; ring]
  exact hit 1

def radiusConstant : ℝ := 2*100^3+1

variable {T p m : ℝ} {H : ℕ}

private theorem cubic_size (R : Dual.Rectangle T (T^p) (T^(p-m)) H)
    (ω : ℝ) {s : ℕ × ℕ} (hs : s ∈ Dual.sites H (Dual.band (T^(p-m)))) :
    |Dual.coeffs T ω s 2| ≤ 2*100^3*T^(-lam p m) := by
  have ha : 0 ≤ Dual.amplitude T s := Real.sqrt_nonneg _
  have ht := R.t
  change |Dual.amplitude T s / (16*(s.2:ℝ)^3)| ≤ _
  rw [abs_of_nonneg (by positivity), ← div_div]
  apply (div_le_div_of_nonneg_right (show Dual.amplitude T s / 16 ≤ Dual.amplitude T s by
    linarith) (by positivity : 0 ≤ (s.2:ℝ)^3)).trans
  apply (R.inverse_powers hs 3).trans_eq
  rw [div_pow, ← Real.rpow_mul_natCast ht.le,
    show -lam p m = p-(p-m)*(↑(3:ℕ):ℝ) by unfold lam; push_cast; ring, Real.rpow_sub ht]
  ring

private theorem width_three (ht : 1 ≤ T) (lo : 9/14 ≤ p) (mh : m ≤ m₀ p) :
    width (Dual.cubicLength T p m) 2 ≤ T^(-lam p m) := by
  have hj := (Dual.cubic_bounds ht lo mh).2.1
  have ht' : 0 < T := by linarith
  change 1/(24*(Dual.cubicLength T p m:ℝ)^3) ≤ _
  calc
    _ ≤ 1/(T^(x p m))^3 := by
      apply one_div_le_one_div_of_le (by positivity)
      have h := pow_le_pow_left₀ (by positivity) hj 3
      linarith [show 0 ≤ (Dual.cubicLength T p m:ℝ)^3 by positivity]
    _ ≤ _ := by
      rw [← Real.rpow_mul_natCast ht'.le, one_div, ← Real.rpow_neg ht'.le]
      apply Real.rpow_le_rpow_of_exponent_le ht
      unfold x lam
      push_cast
      linarith

theorem box_subset (ht : 1 ≤ T) (lo : 9/14 ≤ p) (mh : m ≤ m₀ p)
    (R : Dual.Rectangle T (T^p) (T^(p-m)) H)
    (ω : ℝ) {s : ℕ × ℕ} (hs : s ∈ Dual.sites H (Dual.band (T^(p-m)))) :
    box (Dual.cubicLength T p m) (point (Dual.coeffs T ω s)) ⊆
      window (radiusConstant*T^(-lam p m)) := by
  intro y hy
  let J := Dual.cubicLength T p m
  let c := Dual.coeffs T ω s
  have hj : 1 ≤ (J:ℝ) := by exact_mod_cast (Dual.cubic_bounds ht lo mh).1
  have h (i : Fin 3) : |y i| ≤ width J i + |point c i| := by
    apply le_trans _ (add_le_add_left (mem_box.mp hy i) |point c i|)
    simpa using abs_add_le (y i - point c i) (point c i)
  have hw (i : Fin 3) : width J i ≤ 1/2 := by
    unfold width
    exact one_div_le_one_div_of_le (by norm_num)
      (by linarith [one_le_pow₀ hj (n := i.val+1)])
  rw [mem_window]
  refine ⟨(h 0).trans ?_, (h 1).trans ?_, (h 2).trans ?_⟩
  · exact (add_le_add (hw 0) (abs_sub_round (c 0))).trans (by norm_num)
  · exact (add_le_add (hw 1) (abs_sub_round (c 1))).trans (by norm_num)
  · apply (add_le_add (width_three ht lo mh) (cubic_size R ω hs)).trans_eq
    unfold radiusConstant
    ring

end GaussCircle.Cubic.Smoothing
