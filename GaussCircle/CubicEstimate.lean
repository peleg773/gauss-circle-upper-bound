module

public import GaussCircle.CubicLengths

/-! Removing the lower threshold on T, then inserting the actual pair
count in the right side of (46). The analytic reduction to (46) itself
is a separate input. -/

@[expose] public noncomputable section
namespace GaussCircle.Cubic

open Real Finset
open scoped Classical

variable {T p m C X Y : ℝ}

theorem pairCount_nonneg (T H U X Y : ℝ) : 0 ≤ pairCount T H U X Y := by
  unfold pairCount
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => Nat.cast_nonneg _

theorem trivial_count {H U : ℝ} (hh : 1 ≤ H) (hu : 1 ≤ U) (T X Y : ℝ) :
    pairCount T H U X Y / (H*U)^2 ≤ 36 := by
  have hp : 0 < H := by linarith
  have hq : 0 < U := by linarith
  let I : Finset ℤ := Ico ⌈H⌉ ⌈2*H⌉
  let Q := integers (U/100) (2*U)
  have hi : (I.card:ℝ) ≤ 2*H := by
    have hh' : I ⊆ integers H (2*H) := by
      intro a ha
      rw [mem_integers]
      obtain ⟨ha',ha''⟩ := mem_Ico.mp ha
      exact ⟨Int.ceil_le.mp ha', (Int.lt_ceil.mp ha'').le⟩
    exact (Nat.cast_le.mpr (card_le_card hh')).trans
      ((count_integers (by linarith : H ≤ 2*H)).trans (by linarith))
  have hQ : (Q.card:ℝ) ≤ 3*U :=
    (count_integers (by linarith : U/100 ≤ 2*U)).trans (by linarith)
  apply (div_le_iff₀ (by positivity : 0 < (H*U)^2)).mpr
  apply le_trans (b := ∑ _a ∈ I, ∑ _b ∈ I, ((Q ×ˢ Q).card:ℝ))
  · apply sum_le_sum
    intro a _
    exact sum_le_sum fun b _ => Nat.cast_le.mpr (card_le_card (filter_subset _ _))
  · simp only [sum_const, card_product, Nat.cast_mul, nsmul_eq_mul]
    apply le_trans (b := (2*H)*(2*H*(3*U*(3*U))))
    · gcongr
    exact le_of_eq (by ring)

/-- A deliberately large explicit constant absorbs the bounded initial
range where the two harmonic scales do not yet separate. -/
def spacingConstant (C : ℝ) := 10^60*C + 36*(10^10*C^2)^(1000:ℝ)

theorem spacingConstant_ge (hC : 1 ≤ C) : 1 ≤ spacingConstant C := by
  unfold spacingConstant
  linarith [show 0 ≤ (10^10*C^2)^(1000:ℝ) by positivity]

def ratio45 (T p m X Y : ℝ) : ℝ :=
  let H := T ^ (h p m)
  let U := T ^ (p-m)
  pairCount T H U X Y / (H*U)^2

theorem ratio45_nonneg (T p m X Y : ℝ) : 0 ≤ ratio45 T p m X Y :=
  div_nonneg (pairCount_nonneg _ _ _ _ _) (sq_nonneg _)

/-- The estimate on p. 29, with uniform constants, for every T ≥ 1. -/
theorem spacing_all (hT : 1 ≤ T) (lo : 9/14 ≤ p) (hi : p ≤ 29/42)
    (ml : 1/2 - 9*p/56 ≤ m) (mh : m ≤ m₀ p) (hC : 1 ≤ C) (hx : 0 ≤ X)
    (hX : X ≤ C/(J T p m)^2) (hY : Y ≤ 2*C/(J T p m)^3) :
    ratio45 T p m X Y ≤ spacingConstant C*(1+log T) * T^(-(47*p/28 - 2*m)) := by
  have ht : 0 < T := by linarith
  have hc : 0 < C := by linarith
  have hl := log_nonneg hT
  rcases le_total (10^10*C^2) (T^(1/1000:ℝ)) with h | h
  · apply (pair_spacing hT lo hi ml mh hC h hx hX hY).trans
    have hk : 10^60*C ≤ spacingConstant C := le_add_of_nonneg_right (by positivity)
    gcongr
  · unfold m₀ θ at mh
    have hh : 1 ≤ T ^ (GaussCircle.h p m) := one_le_rpow hT (by unfold GaussCircle.h; linarith)
    have hu : 1 ≤ T ^ (p-m) := one_le_rpow hT (by linarith)
    apply (trivial_count hh hu T X Y).trans
    rw [Real.rpow_neg ht.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity : 0 < T^(47*p/28-2*m))]
    have hle : T ≤ (10^10*C^2)^(1000:ℝ) := by
      have hs := Real.rpow_le_rpow (by positivity : 0 ≤ T^(1/1000:ℝ)) h
        (by norm_num : (0:ℝ) ≤ 1000)
      rw [← Real.rpow_mul ht.le, show (1/1000:ℝ)*1000 = 1 by norm_num, Real.rpow_one] at hs
      exact hs
    have hp := (Real.rpow_le_self_of_one_le hT (by linarith : 47*p/28-2*m ≤ 1)).trans hle
    have hk := spacingConstant_ge hC
    have h' : 36*(10^10*C^2)^(1000:ℝ) ≤ spacingConstant C := le_add_of_nonneg_left (by positivity)
    apply (mul_le_mul_of_nonneg_left hp (by norm_num : (0:ℝ) ≤ 36)).trans
    exact h'.trans (le_mul_of_one_le_right (zero_le_one.trans hk) (by linarith))

/-- Expression on the right of (46), with X and Y as in pairCount. -/
def rhs46 (T p m X Y : ℝ) : ℝ :=
  T^(p/4) + T^(p/2) * (T^(max (-(lam p m)) 0)*ratio45 T p m X Y)^(1/qStar p m)

theorem order_bound (lo : 9/14 ≤ p) (hi : p ≤ 29/42) (ml : 1/2 - 9*p/56 ≤ m)
    (mh : m ≤ m₀ p) : 8 ≤ qStar p m := by
  unfold m₀ θ at mh
  have hx : 0 < x p m := by unfold x; linarith
  have h : max (lam p m) 0 ≤ 2*x p m := by
    unfold lam x
    apply max_le <;> linarith
  have hh : 2*max (lam p m) 0/x p m ≤ 4 := (div_le_iff₀ hx).mpr (by linarith)
  unfold qStar
  linarith

theorem quarter_le (lo : 9/14 ≤ p) (hi : p ≤ 29/42) (ml : 1/2 - 9*p/56 ≤ m)
    (mh : m ≤ m₀ p) : p/4 ≤ cubic p m := by
  unfold m₀ θ at mh
  unfold cubic
  split
  · linarith [div_nonneg (sq_nonneg p) (show 0 ≤ 1008*(5*p-6*m) by linarith)]
  · linarith

/-- Unconditional evaluation of (46) including the full pair factor,
the long-interval correction and the logarithm from the harmonic sum. -/
theorem estimate46 (hT : 1 ≤ T) (lo : 9/14 ≤ p) (hi : p ≤ 29/42)
    (ml : 1/2 - 9*p/56 ≤ m) (mh : m ≤ m₀ p) (hC : 1 ≤ C) (hx : 0 ≤ X)
    (hX : X ≤ C/(J T p m)^2) (hY : Y ≤ 2*C/(J T p m)^3) :
    rhs46 T p m X Y ≤ (1+spacingConstant C)*(1+log T)*T^(cubic p m) := by
  let K := spacingConstant C*(1+log T)
  let a := max (-(lam p m)) 0
  let u := 47*p/28-2*m
  let q := 1/qStar p m
  have ht : 0 < T := by linarith
  have hl := log_nonneg hT
  have hK : 1 ≤ K := one_le_mul_of_one_le_of_one_le (spacingConstant_ge hC) (by linarith)
  have hK' : 0 < K := by linarith
  have hq : 1 ≤ qStar p m := by linarith [order_bound lo hi ml mh]
  have hq' : 0 < qStar p m := by linarith
  have hq₀ : 0 ≤ q := by unfold q; positivity
  have hq₁ : q ≤ 1 := (div_le_iff₀ hq').mpr (by linarith)
  have hh : T^a * ratio45 T p m X Y ≤ K * T^(a-u) := by
    apply (mul_le_mul_of_nonneg_left (spacing_all hT lo hi ml mh hC hx hX hY)
      (by positivity : 0 ≤ T^a)).trans
    change T^a*(K*T^(-u)) ≤ _
    rw [sub_eq_add_neg, Real.rpow_add ht]
    exact le_of_eq (by ring)
  have hr := ratio45_nonneg T p m X Y
  have he : (T^a * ratio45 T p m X Y)^q ≤ K * T^((a-u)*q) := by
    apply (Real.rpow_le_rpow (by positivity) hh hq₀).trans
    rw [Real.mul_rpow hK'.le (by positivity : 0 ≤ T^(a-u)), ← Real.rpow_mul ht.le]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le hK hq₁) (by positivity)
  have he' : T^(p/2)*(T^a * ratio45 T p m X Y)^q ≤ K*T^(cubic p m) := by
    apply (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ T^(p/2))).trans
    rw [mul_left_comm, ← Real.rpow_add ht, ← pair_identity lo mh]
    have h : p/2+(a-u)*q = pairPower p m := by unfold a u q pairPower; ring
    rw [h]
  have hlow := Real.rpow_le_rpow_of_exponent_le hT (quarter_le lo hi ml mh)
  change T^(p/4) + T^(p/2)*(T^a * ratio45 T p m X Y)^q ≤ _
  apply (add_le_add hlow he').trans
  unfold K
  linarith [mul_nonneg hl (show 0 ≤ T^(cubic p m) by positivity)]


/-- Conditional last step of Lemma 8 for the actual reciprocal block.
The premise is the reduction in (46); no pair or discrepancy estimate
is needed from the caller. -/
theorem lemma8_of_46 {η A : ℝ} (b : Block T) (hT : 4 ≤ T)
    (lo : 9/14 ≤ b.p) (ml : 1/2 - 9*b.p/56 ≤ b.m) (mh : b.m ≤ m₀ b.p)
    (hA : 0 ≤ A) (hη : 0 < η) (hC : 1 ≤ C) (hx : 0 ≤ X)
    (hX : X ≤ C/(J T b.p b.m)^2) (hY : Y ≤ 2*C/(J T b.p b.m)^3)
    (eq46 : b.S ≤ A*T^η * rhs46 T b.p b.m X Y) :
    b.S ≤ A*(1+spacingConstant C)*(1+η⁻¹)*T^(cubic b.p b.m + 2*η) := by
  have ht : 0 < T := by linarith
  have ht' : 1 ≤ T := by linarith
  have hg := estimate46 ht' lo (b.parameters hT).2.1 ml mh hC hx hX hY
  have hk : 0 < 1+spacingConstant C := by linarith [spacingConstant_ge hC]
  have hl : 1+log T ≤ (1+η⁻¹)*T^η := by
    have h := Real.log_le_sub_one_of_pos (show 0 < T^η by positivity)
    rw [Real.log_rpow ht] at h
    have h' : log T ≤ η⁻¹*T^η := (le_inv_mul_iff₀ hη).mpr (by linarith)
    linarith [Real.one_le_rpow ht' hη.le]
  apply eq46.trans
  apply (mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ A*T^η)).trans
  calc
    _ ≤ A*T^η * ((1+spacingConstant C)*((1+η⁻¹)*T^η)*T^(cubic b.p b.m)) := by
      gcongr
    _ = _ := by
      rw [Real.rpow_add ht, show 2*η = η+η by ring, Real.rpow_add ht η η]
      ring

end GaussCircle.Cubic
