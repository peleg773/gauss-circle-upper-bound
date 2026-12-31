module

public import GaussCircle.CubicSieveSites

/-! The short-interval exponent is λ₊/x. The number of intervals used
for the moment is O(T^((-λ)₊+η)), including the finite-mesh loss. -/
set_option maxHeartbeats 900000
@[expose] public noncomputable section
namespace GaussCircle.Cubic.Smoothing
open MeasureTheory

variable {T p m η τ K : ℝ} {J : ℕ}

private theorem range_bounds (lo : 9/14 ≤ p) (hi : p ≤ 29/42)
    (ml : 1/2 - 9*p/56 ≤ m) (mh : m ≤ m₀ p) :
    0 < x p m ∧ x p m ≤ 1 ∧ 0 ≤ max (lam p m) 0 / x p m ∧
      max (lam p m) 0 / x p m ≤ 2 := by
  unfold m₀ θ at mh
  have hx : 0 < x p m := by unfold x; linarith
  refine ⟨hx, by unfold x; linarith, div_nonneg (le_max_right _ _) hx.le, ?_⟩
  rw [div_le_iff₀ hx]
  unfold lam x
  apply max_le <;> linarith

private theorem cover_size (ht : 1 ≤ T) (hx : 0 < x p m) (hx' : x p m ≤ 1)
    (he : 0 < η) (hj : (J:ℝ) ≤ T^(x p m)) (htau : 0 ≤ τ)
    (htau' : τ ≤ max (lam p m) 0 / x p m + η) :
    2*(radiusConstant*T^(-lam p m))*(J:ℝ)^τ+1 ≤
      (2*radiusConstant+1)*(T^(max (-lam p m) 0)*T^η) := by
  have ht' : 0 < T := by linarith
  have hr : 0 < radiusConstant := by unfold radiusConstant; positivity
  have hpow : (J:ℝ)^τ ≤ T^(max (lam p m) 0 + η) := by
    apply (Real.rpow_le_rpow (by positivity) hj htau).trans
    rw [← Real.rpow_mul ht'.le]
    apply Real.rpow_le_rpow_of_exponent_le ht
    apply (mul_le_mul_of_nonneg_left htau' hx.le).trans
    rw [mul_add, mul_div_cancel₀ _ hx.ne']
    exact add_le_add le_rfl (mul_le_of_le_one_left he.le hx')
  have hlong : -lam p m + (max (lam p m) 0 + η) = max (-lam p m) 0 + η := by
    rcases le_total (lam p m) 0 with h|h
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]; ring
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]; ring
  rw [add_mul, one_mul]
  refine add_le_add ((mul_le_mul_of_nonneg_left hpow (by positivity :
    0 ≤ 2*(radiusConstant*T^(-lam p m)))).trans_eq ?_)
    (one_le_mul_of_one_le_of_one_le (Real.one_le_rpow ht (le_max_right _ _))
      (Real.one_le_rpow ht he.le))
  rw [← mul_assoc 2 radiusConstant, mul_assoc, ← Real.rpow_add ht', hlong, Real.rpow_add ht']

def loss (K : ℝ) := 12^3 * 4 * (2*radiusConstant+1) * K

theorem loss_ge (hk : 1 ≤ K) : 1 ≤ loss K := by
  unfold loss radiusConstant
  linarith

private theorem reprice (ht : 1 ≤ T) (hj : 0 < J) (hjt : (J:ℝ) ≤ T)
    (hk : 1 ≤ K) (he : 0 < η) (a q : ℝ) :
    4*((2*radiusConstant+1)*(T^a*T^η)) * (K*(J:ℝ)^(q-6+η)) ≤
      boxVol J * (loss K*T^(2*η)*T^a) * (J:ℝ)^q := by
  have ht' : 0 < T := by linarith
  have hj' : 0 < (J:ℝ) := by positivity
  have hr : 0 < radiusConstant := by unfold radiusConstant; positivity
  have hK : 0 < K := by linarith
  rw [Real.rpow_add hj', Real.rpow_sub hj', Real.rpow_ofNat]
  calc
    _ ≤ 4*((2*radiusConstant+1)*(T^a*T^η)) * (K*((J:ℝ)^q/(J:ℝ)^6*T^η)) := by
      gcongr
    _ = _ := by
      rw [show 2*η = η+η by ring, Real.rpow_add ht' η η]
      unfold boxVol loss
      field_simp

/-- With counting measure on the shifts and ordinary Lebesgue measure
in frequency space, the cubic moment costs v J^q times the stated loss.
The extra factor for negative λ is outside the mesh loss. -/
theorem scaled_moment (gm : Moment) (he : 0 < η) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {T p m : ℝ}, 1 ≤ T → 9/14 ≤ p → p ≤ 29/42 →
      1/2 - 9*p/56 ≤ m → m ≤ m₀ p →
      let J := Dual.cubicLength T p m
      ∀ b : Fin J → ℂ, (∀ k, ‖b k‖ ≤ 1) →
        (∫ y in window (radiusConstant*T^(-lam p m)), ‖weyl J b y‖ ^ qStar p m) ≤
          boxVol J * (K*T^(2*η)*T^(max (-lam p m) 0)) * (J:ℝ)^(qStar p m) := by
  obtain ⟨K,hk,uniform⟩ := mesh gm he
  refine ⟨loss K, loss_ge hk, ?_⟩
  intro T p m ht lo hi ml mh J b hb
  have ht' : 0 < T := by linarith
  have hK : 0 < K := by linarith
  obtain ⟨hx,hx',hσ,hσ'⟩ := range_bounds lo hi ml mh
  obtain ⟨τ,hτ,hτ',hnear,hgm⟩ := uniform _ hσ hσ'
  obtain ⟨hj,_,hjt⟩ := Dual.cubic_bounds ht lo mh
  have hr : 0 < radiusConstant := by unfold radiusConstant; positivity
  have hq : 12-2*τ ≤ qStar p m := by
    unfold qStar
    rw [mul_div_assoc]
    linarith
  apply (window_moment hgm hk hj hτ' (by positivity :
    0 < radiusConstant*T^(-lam p m)) hq hb).trans
  have hc := cover_size ht hx hx' he hjt (hσ.trans hτ) hnear
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ) ≤ 4))
    (by positivity : 0 ≤ K*(J:ℝ)^(qStar p m-6+η))).trans
    (reprice ht hj (hjt.trans (Real.rpow_le_self_of_one_le ht hx')) hk he _ _)

end GaussCircle.Cubic.Smoothing
