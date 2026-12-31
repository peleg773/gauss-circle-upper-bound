module

public import GaussCircle.SmallHSaddle

/-! A local quadratic approximation on the integer sites of a saddle.
Its error is bounded absolutely, without a logarithm or a dependence on
the length of the original clip. -/
@[expose] public noncomputable section
namespace GaussCircle.SmallH

open VanDerCorput Real Finset

theorem weight_sq {X : ℝ} (c : ℝ) (hX : 0 < X) {q : ℤ} (hq : 0 < (q : ℝ)) :
    8*q*(saddleWeight X q)^2 = 4*saddlePoint X c q + c := by
  unfold saddleWeight saddlePoint
  rw [div_pow, mul_pow, ← rpow_mul_natCast hX.le, ← rpow_mul_natCast hq.le,
    show (1/4:ℝ) * ↑(2:ℕ) = 1/2 by norm_num,
    show (3/4:ℝ) * ↑(2:ℕ) = 1+1/2 by norm_num, rpow_add hq, rpow_one,
    ← sqrt_eq_rpow, ← sqrt_eq_rpow, sqrt_div hX.le]
  have h : 0 < √(q : ℝ) := by positivity
  field_simp
  ring

def quadratic (X c : ℝ) (q i : ℤ) :=
  (((i : ℝ) - saddlePoint X c q) / saddleWeight X q)^2 / 2

theorem quadratic_identity {X c : ℝ} (hX : 0 < X) {q i : ℤ}
    (hq : 0 < (q : ℝ)) (hi : 0 < 4*(i : ℝ)+c) :
    X/(4*i+c) + q*(i : ℝ) = (√(X*q)-c/4*q) + quadratic X c q i -
      2*((i : ℝ)-saddlePoint X c q)^3/((saddleWeight X q)^2 * (4*i+c)) := by
  have hp : 0 < 4*saddlePoint X c q + c := by
    rw [← weight_sq c hX hq]
    unfold saddleWeight
    positivity
  have he := (div_eq_iff (pow_ne_zero 2 hp.ne')).mp (saddle_equation c hX hq)
  have h₁ : X/(4*i+c) + q*(i : ℝ) - (X/(4*saddlePoint X c q+c) + q*saddlePoint X c q) =
      4*q*((i : ℝ)-saddlePoint X c q)^2/(4*i+c) := by
    generalize saddlePoint X c q = z at hp he ⊢
    rw [show X = q*(4*z+c)^2/4 by linarith only [he]]
    field_simp
    ring
  have hw : 0 < saddleWeight X q := by unfold saddleWeight; positivity
  rw [← saddle_value c hX hq, show X/(4*i+c) + q*(i : ℝ) =
    4*q*((i : ℝ)-saddlePoint X c q)^2/(4*i+c) +
      (X/(4*saddlePoint X c q+c) + q*saddlePoint X c q) by linarith only [h₁]]
  unfold quadratic
  rw [add_comm, add_sub_assoc]
  congr 1
  rw [div_pow]
  field_simp
  linear_combination ((i : ℝ)-saddlePoint X c q)^2 * weight_sq c hX hq

private theorem local_error {X c V M : ℝ} (hX : 0 < X) {q i : ℤ}
    (hq : 0 < (q : ℝ)) (hM : 0 < M) (hV : 0 < V)
    (hi : M ≤ 4*(i : ℝ)+c) (h : |(i : ℝ)-saddlePoint X c q| ≤ V * saddleWeight X q) :
    ‖e (X/(4*i+c)) - e (√(X*q)-c/4*q) * e (quadratic X c q i)‖ ≤
      16 * V^3 * saddleWeight X q / M := by
  have hp := hM.trans_le hi
  have hw : 0 < saddleWeight X q := by unfold saddleWeight; positivity
  have he : e (X/(4*i+c)) = e (X/(4*i+c) + q*(i : ℝ)) := by
    rw [← Int.cast_mul, e_add, e_int, mul_one]
  rw [he, ← e_add]
  refine (e_lipschitz _ _).trans ?_
  rw [quadratic_identity hX hq hp, sub_right_comm, sub_self, zero_sub, abs_neg,
    abs_div, abs_mul, abs_pow, abs_of_pos (by norm_num : (0:ℝ) < 2),
    abs_of_pos (by positivity : 0 < (saddleWeight X q)^2 * (4*i+c))]
  calc
    _ ≤ 8 * (2 * (V * saddleWeight X q)^3 / ((saddleWeight X q)^2 * M)) := by gcongr
    _ = _ := by field_simp; norm_num

/-- Normalized saddle width. The width is at most the Hessian scale,
and its fourth power is at most the number scale of dual frequencies.
These two restrictions ensure disjointness and bounded Taylor error. -/
def windowPower (p m : ℝ) := min (m-p/2) ((p-m)/4)

def window (T p m : ℝ) := T ^ windowPower p m

private theorem window_budget {T p m : ℝ} (ht : 1 ≤ T) :
    window T p m ^ 4 * (T ^ (m-p/2))^2 ≤ T ^ m := by
  have h : 0 < T := by linarith
  unfold window
  rw [← rpow_mul_natCast h.le, ← rpow_mul_natCast h.le, ← rpow_add h]
  apply rpow_le_rpow_of_exponent_le ht
  push_cast
  linarith [show windowPower p m ≤ (p-m)/4 from min_le_right _ _]

/-- On a full or partial window of width V times the stationary-phase
weight, the entire Taylor error in one frequency is O(1). -/
theorem local_quadratic {T : ℝ} (b : Block T) (hT : 4 ≤ T)
    (h₁ : b.m ≤ b.p) (h₂ : b.p ≤ 2*b.m)
    {X c : ℝ} (hx : b.H*T ≤ X) (hX : X ≤ 2*(b.H*T)) (hc : |c| ≤ 1)
    {q : ℤ} (hq : q ∈ frequencies b X c) {s : Finset ℤ} (hs : s ⊆ b.indices)
    (hw : ∀ i ∈ s, |(i : ℝ)-saddlePoint X c q| ≤ window T b.p b.m * saddleWeight X q) :
    ‖(∑ i ∈ s, e (X/(4*i+c))) -
      e (√(X*q) - c/4*q) * ∑ i ∈ s, e (quadratic X c q i)‖ ≤ 33280 := by
  let V := window T b.p b.m
  let D := T ^ (b.m-b.p/2)
  have ht : 1 ≤ T := by linarith
  have hp : 0 < T := by linarith
  have hh : 0 < b.H := by linarith [b.Hge]
  have hxp : 0 < X := (by positivity : 0 < b.H*T).trans_le hx
  have hv : 1 ≤ V := Real.one_le_rpow ht (le_min (by linarith) (by linarith))
  have hd : 1 ≤ D := Real.one_le_rpow ht (by linarith)
  have hv' : 0 < V := by linarith
  have hd' : 0 < D := by linarith
  have hm := b.Mpos
  obtain ⟨hq',hsq⟩ := (mem_frequencies b hT hx hX hc q).mp hq
  have hqr : 0 < (q : ℝ) := by exact_mod_cast hq'
  have hW : 0 < saddleWeight X q := by unfold saddleWeight; positivity
  have hW' : saddleWeight X q ≤ 32*D := saddleWeight_le ht (by rwa [← HT_eq b hT])
    (by rwa [← HT_eq b hT]) q (saddle_range b hT hx hX hc hq' hsq).1
  have hcard : (s.card : ℝ) ≤ 65*V*D := by
    refine (card_le_of_span (by positivity : 0 ≤ 2*V*saddleWeight X q) ?_).trans ?_
    · intro i hi j hj _
      change (j : ℝ)-i ≤ 2*window T b.p b.m*saddleWeight X q
      linarith [(abs_le.mp (hw i hi)).1, (abs_le.mp (hw j hj)).2]
    · linarith [mul_le_mul_of_nonneg_left hW' hv'.le, one_le_mul_of_one_le_of_one_le hv hd]
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (norm_sum_le_of_le s (fun i hi => local_error hxp hqr hm hv' ?_ (hw i hi))).trans ?_
  · linarith [(indices_inside b i (hs hi)).1, (abs_le.mp hc).1, M_ge b hT]
  rw [sum_const, nsmul_eq_mul]
  have he : V^4 * D^2 ≤ b.M := by rw [M_eq b hT]; exact window_budget ht
  calc
    _ ≤ 65*V*D * (16*V^3*(32*D)/b.M) := by gcongr
    _ = 33280 * (V^4 * D^2)/b.M := by ring
    _ ≤ 33280 := (div_le_iff₀ hm).mpr (by linarith)

end GaussCircle.SmallH
