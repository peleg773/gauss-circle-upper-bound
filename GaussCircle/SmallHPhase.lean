module

public import GaussCircle.VanDerCorputSecond

/-! Second differences of the reciprocal phase and of its correlations.
The translated denominator and the constant term are independent, so the
same estimates apply to each of the four phases of a disk block. -/
@[expose] public noncomputable section
namespace GaussCircle.SmallH

open VanDerCorput

theorem phase_form (P : Phase) (j T : ℝ) :
    ∃ c d : ℝ, |c| ≤ 1 ∧ ∀ a : ℤ, j * P.eval T a = j*T/(4*a+c) + d := by
  cases P with
  | denomPlus => exact ⟨1, 0, by norm_num, fun a => by simp [Phase.eval, mul_div_assoc]⟩
  | denomMinus => exact ⟨-1, 0, by norm_num, fun a => by simp [Phase.eval, mul_div_assoc, sub_eq_add_neg]⟩
  | shiftPlus => exact ⟨0, j/4, by norm_num, fun a => by simp [Phase.eval]; ring⟩
  | shiftMinus => exact ⟨0, -j/4, by norm_num, fun a => by simp [Phase.eval]; ring⟩

/-- Scaled reciprocal. We only use the extra unit of room on the right
to evaluate a forward difference at the last index of an interval. -/
private def g (M c : ℝ) (i : ℤ) := M / (4*i+c)
private def valid (M : ℝ) (i : ℤ) := M ≤ (i : ℝ) ∧ (i : ℝ) ≤ 2*M+1

variable {M c : ℝ} (hM : 1 ≤ M) (hc : |c| ≤ 1)

include hM hc in
private theorem den_pos {i : ℤ} (hi : valid M i) : 0 < 4*(i : ℝ)+c := by
  linarith [hi.1, (abs_le.mp hc).1]

include hM hc in
private theorem g_bounds {i : ℤ} (hi : valid M i) :
    1/16 ≤ g M c i ∧ g M c i ≤ 1 := by
  have hp := den_pos hM hc hi
  unfold g
  rw [le_div_iff₀ hp, div_le_iff₀ hp]
  constructor <;> linarith [hi.1, hi.2, (abs_le.mp hc).1, (abs_le.mp hc).2]

include hM hc in
private theorem g_diff {i j : ℤ} (hi : valid M i) (hj : valid M j) :
    g M c i - g M c j = (4 * ((j : ℝ)-i) / M) * g M c i * g M c j := by
  have hp : 0 < M := by linarith
  have hi' := den_pos hM hc hi
  have hj' := den_pos hM hc hj
  unfold g
  field_simp
  ring

private def weight (M c : ℝ) (i j : ℤ) :=
  g M c i * g M c j * g M c (i+1) + g M c j * g M c (i+1) * g M c (j+1)

private theorem valid_pair {i : ℤ} (hi : M ≤ (i : ℝ) ∧ (i : ℝ) ≤ 2*M) :
    valid M i ∧ valid M (i+1) := by
  unfold valid
  push_cast
  constructor <;> constructor <;> linarith [hi.1, hi.2]

include hM hc in
private theorem step_eq (X d : ℝ) {i : ℤ} (hi : M ≤ (i : ℝ) ∧ (i : ℝ) ≤ 2*M) :
    step (fun i => X/(4*i+c) + d) i = -(4*X/M^2) * (g M c i * g M c (i+1)) := by
  have hp : 0 < M := by linarith
  have hi' := den_pos hM hc (valid_pair hi).1
  have hi'' := den_pos hM hc (valid_pair hi).2
  unfold step g
  push_cast at hi'' ⊢
  field_simp
  ring

include hM hc in
private theorem curvature_eq (X d : ℝ) {i j : ℤ}
    (hi : M ≤ (i : ℝ) ∧ (i : ℝ) ≤ 2*M) (hj : M ≤ (j : ℝ) ∧ (j : ℝ) ≤ 2*M) :
    step (fun i => X/(4*i+c) + d) j - step (fun i => X/(4*i+c) + d) i =
    16 * X/M^3 * ((j : ℝ) - i) * weight M c i j := by
  have hp : 0 < M := by linarith
  rw [step_eq hM hc _ _ hj, step_eq hM hc _ _ hi, ← mul_sub]
  have h₁ := g_diff hM hc (valid_pair hi).1 (valid_pair hj).1
  have h₂ := g_diff hM hc (valid_pair hi).2 (valid_pair hj).2
  rw [show ((j+1 : ℤ) : ℝ) - ↑(i+1 : ℤ) = (j : ℝ)-i by push_cast; ring] at h₂
  have he : g M c j * g M c (j+1) - g M c i * g M c (i+1) =
      -(4 * ((j : ℝ)-i) / M) * weight M c i j := by
    unfold weight
    linear_combination -g M c (i+1) * h₁ - g M c j * h₂
  rw [he]
  field_simp
  ring

private theorem triple {x y z : ℝ} (hx : 1/16 ≤ x ∧ x ≤ 1)
    (hy : 1/16 ≤ y ∧ y ≤ 1) (hz : 1/16 ≤ z ∧ z ≤ 1) :
    (1/16)^3 ≤ x*y*z ∧ x*y*z ≤ 1 := by
  have h : 0 < x := by linarith [hx.1]
  have h' : 0 < y := by linarith [hy.1]
  have h'' : 0 < z := by linarith [hz.1]
  constructor
  · rw [pow_succ, sq]
    gcongr <;> first | exact hx.1 | exact hy.1 | exact hz.1
  · simpa using mul_le_mul (mul_le_mul hx.2 hy.2 h'.le zero_le_one) hz.2 h''.le
      (by norm_num)

include hM hc in
private theorem weight_bounds {i j : ℤ}
    (hi : M ≤ (i : ℝ) ∧ (i : ℝ) ≤ 2*M) (hj : M ≤ (j : ℝ) ∧ (j : ℝ) ≤ 2*M) :
    2*(1/16)^3 ≤ weight M c i j ∧ weight M c i j ≤ 2 := by
  have a := g_bounds hM hc (valid_pair hi).1
  have b := g_bounds hM hc (valid_pair hi).2
  have u := g_bounds hM hc (valid_pair hj).1
  have v := g_bounds hM hc (valid_pair hj).2
  have h₁ := triple a u b
  have h₂ := triple u b v
  unfold weight
  constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]

private theorem four {x y z w : ℝ} (hx : 1/16 ≤ x ∧ x ≤ 1)
    (hy : 1/16 ≤ y ∧ y ≤ 1) (hz : 1/16 ≤ z ∧ z ≤ 1) (hw : 1/16 ≤ w ∧ w ≤ 1) :
    (1/16)^4 ≤ x*y*z*w ∧ x*y*z*w ≤ 1 := by
  have h := triple hx hy hz
  rw [pow_succ]
  exact ⟨mul_le_mul h.1 hw.1 (by norm_num) (by linarith [h.1]),
    (mul_le_mul h.2 hw.2 (by linarith [hw.1]) zero_le_one).trans_eq (one_mul _)⟩

include hM hc in
private theorem triple_diff {i j k r : ℤ} (hr : 0 ≤ r)
    (hi : valid M i) (hj : valid M j) (hk : valid M k)
    (hi' : valid M (i+r)) (hj' : valid M (j+r)) (hk' : valid M (k+r)) :
    let D := g M c i * g M c j * g M c k - g M c (i+r) * g M c (j+r) * g M c (k+r)
    4*r/M * (3*(1/16)^4) ≤ D ∧ D ≤ 4*r/M * 3 := by
  let a := g M c
  have eq (u : ℤ) (hu : valid M u) (hu' : valid M (u+r)) :
      a u - a (u+r) = 4 * r / M * a u * a (u+r) := by
    have hh := g_diff hM hc hu hu'
    rw [Int.cast_add, add_sub_cancel_left] at hh
    exact hh
  have hd : a i * a j * a k - a (i+r) * a (j+r) * a (k+r) =
      4*r/M * (a i * a (i+r) * a j * a k + a (i+r) * a j * a (j+r) * a k +
        a (i+r) * a (j+r) * a k * a (k+r)) := by
    linear_combination a j * a k * eq i hi hi' + a (i+r) * a k * eq j hj hj' +
      a (i+r) * a (j+r) * eq k hk hk'
  have h₁ := four (g_bounds hM hc hi) (g_bounds hM hc hi') (g_bounds hM hc hj) (g_bounds hM hc hk)
  have h₂ := four (g_bounds hM hc hi') (g_bounds hM hc hj) (g_bounds hM hc hj') (g_bounds hM hc hk)
  have h₃ := four (g_bounds hM hc hi') (g_bounds hM hc hj') (g_bounds hM hc hk) (g_bounds hM hc hk')
  dsimp only [a] at hd
  dsimp only
  rw [hd]
  have hm : 0 < M := by linarith
  constructor <;> apply mul_le_mul_of_nonneg_left _ (by positivity) <;>
    linarith [h₁.1, h₁.2, h₂.1, h₂.2, h₃.1, h₃.2]

include hM hc in
private theorem weight_diff {i j r : ℤ} (hr : 0 ≤ r)
    (hi : M ≤ (i : ℝ) ∧ (i : ℝ) ≤ 2*M) (hj : M ≤ (j : ℝ) ∧ (j : ℝ) ≤ 2*M)
    (hi' : M ≤ ((i+r : ℤ) : ℝ) ∧ ((i+r : ℤ) : ℝ) ≤ 2*M)
    (hj' : M ≤ ((j+r : ℤ) : ℝ) ∧ ((j+r : ℤ) : ℝ) ≤ 2*M) :
    4*r/M * (6*(1/16)^4) ≤ weight M c i j - weight M c (i+r) (j+r) ∧
      weight M c i j - weight M c (i+r) (j+r) ≤ 4*r/M * 6 := by
  obtain ⟨a, b⟩ := valid_pair hi
  obtain ⟨u, v⟩ := valid_pair hj
  obtain ⟨a', b'⟩ := valid_pair hi'
  obtain ⟨u', v'⟩ := valid_pair hj'
  rw [show i+r+1 = i+1+r by omega] at b'
  rw [show j+r+1 = j+1+r by omega] at v'
  have h₁ := triple_diff hM hc hr a u b a' u' b'
  have h₂ := triple_diff hM hc hr u b v u' b' v'
  unfold weight
  rw [show i+r+1 = i+1+r by omega, show j+r+1 = j+1+r by omega]
  constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]

/-- Common curvature criterion for the original and differenced sums. -/
def Curved (s : Finset ℤ) (f : ℤ → ℝ) (D : ℝ) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, i ≤ j →
    D^2/256 * ((j : ℝ) - i) ≤ step f j - step f i ∧
    step f j - step f i ≤ 1024 * D^2 * ((j : ℝ) - i)

def Inside (M : ℝ) (s : Finset ℤ) : Prop := ∀ i ∈ s, M ≤ (i : ℝ) ∧ (i : ℝ) ≤ 2*M

theorem Inside.span {s : Finset ℤ} (hs : Inside M s) (i : ℤ) (hi : i ∈ s)
    (j : ℤ) (hj : j ∈ s) (_ : i ≤ j) : (j : ℝ) - i ≤ M := by
  linarith [(hs i hi).1, (hs j hj).2]

include hM in
theorem Curved.bound {s : Finset ℤ} (hs : Inside M s) (hcon : Consecutive s)
    {f : ℤ → ℝ} {D : ℝ} (hD : 0 < D) (hf : Curved s f D) :
    ‖∑ i ∈ s, e (f i)‖ ≤ 200000 * (M * D + D⁻¹) := by
  refine (second_derivative s hcon f (δ := D/16) (A := 262144) (by positivity)
    (by norm_num) hM hs.span ?_).trans ?_
  · intro i hi j hj hij
    obtain ⟨a,b⟩ := hf i hi j hj hij
    constructor <;> linarith
  · rw [inv_div, div_eq_mul_inv (16 : ℝ)]
    have h : 0 < M := by linarith
    linarith [mul_pos h hD, inv_pos.mpr hD]

include hM hc in
theorem curved_reciprocal {s : Finset ℤ} (hs : Inside M s)
    {X U D : ℝ} (hU : 0 < U) (hx : U ≤ X) (hX : X ≤ 2*U)
    (hD : D^2 = U/M^3) (d : ℝ) :
    Curved s (fun i => X/(4*i+c) + d) D := by
  intro i hi j hj hij
  have h : 0 < M := by linarith
  have x : 0 < X := hU.trans_le hx
  have ij : 0 ≤ (j : ℝ) - i := sub_nonneg.mpr (by exact_mod_cast hij)
  rw [curvature_eq hM hc X d (hs _ hi) (hs _ hj), hD]
  obtain ⟨lo, up⟩ := weight_bounds hM hc (hs _ hi) (hs _ hj)
  have h₁ := mul_le_mul_of_nonneg_left lo (show 0 ≤ 16*X/M^3 * ((j : ℝ)-i) by positivity)
  have h₂ := mul_le_mul_of_nonneg_left up (show 0 ≤ 16*X/M^3 * ((j : ℝ)-i) by positivity)
  have hl := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hx
    (show 0 ≤ M^3 by positivity)) ij
  have hu := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hX
    (show 0 ≤ M^3 by positivity)) ij
  have hn : 0 ≤ U/M^3 * ((j : ℝ)-i) := by positivity
  simp only [div_eq_mul_inv, ← inv_pow] at h₁ h₂ hl hu hn ⊢
  constructor <;> linarith only [h₁, h₂, hl, hu, hn]

include hM hc in
theorem curved_correlation {s : Finset ℤ} (hs : Inside M s)
    {r : ℤ} (hr : 0 ≤ r) (hs' : ∀ i ∈ s, M ≤ ((i+r : ℤ) : ℝ) ∧ ((i+r : ℤ) : ℝ) ≤ 2*M)
    {X U D : ℝ} (hU : 0 < U) (hx : U ≤ X) (hX : X ≤ 2*U)
    (hD : D^2 = r*U/M^4) (d : ℝ) :
    let f := fun i : ℤ => X/(4*i+c) + d
    Curved s (fun i => f i - f (i+r)) D := by
  intro f i hi j hj hij
  have h : 0 < M := by linarith
  have x : 0 < X := hU.trans_le hx
  have ij : 0 ≤ (j : ℝ) - i := sub_nonneg.mpr (by exact_mod_cast hij)
  have he : step (fun i => f i - f (i+r)) j - step (fun i => f i - f (i+r)) i =
      (step f j - step f i) - (step f (j+r) - step f (i+r)) := by
    dsimp only [step]
    rw [show j+1+r = j+r+1 by omega, show i+1+r = i+r+1 by omega]
    ring
  rw [he]
  unfold f
  rw [curvature_eq hM hc X d (hs _ hi) (hs _ hj),
    curvature_eq hM hc X d (hs' _ hi) (hs' _ hj),
    show ((j+r : ℤ) : ℝ) - ↑(i+r : ℤ) = (j : ℝ)-i by push_cast; ring, ← mul_sub, hD]
  obtain ⟨lo, up⟩ := weight_diff hM hc hr (hs _ hi) (hs _ hj) (hs' _ hi) (hs' _ hj)
  have h₁ := mul_le_mul_of_nonneg_left lo (show 0 ≤ 16*X/M^3 * ((j : ℝ)-i) by positivity)
  have h₂ := mul_le_mul_of_nonneg_left up (show 0 ≤ 16*X/M^3 * ((j : ℝ)-i) by positivity)
  have hl := mul_le_mul_of_nonneg_right hx (show 0 ≤ r/M^4 * ((j : ℝ)-i) by positivity)
  have hu := mul_le_mul_of_nonneg_right hX (show 0 ≤ r/M^4 * ((j : ℝ)-i) by positivity)
  have hn : 0 ≤ r*U/M^4 * ((j : ℝ)-i) := by positivity
  simp only [div_eq_mul_inv, ← inv_pow] at h₁ h₂ hl hu hn ⊢
  constructor <;> linarith only [h₁, h₂, hl, hu, hn]

end GaussCircle.SmallH
