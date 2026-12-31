module

public import GaussCircle.SmallHWeights
public import GaussCircle.SmallH

/-! Saddle points of the four reciprocal phases and the precise remaining
transformation step in the middle range of the exponent pair (2/7, 4/7).
The cancellation in the weighted dual sum is unconditional. -/
@[expose] public noncomputable section
namespace GaussCircle.SmallH

open VanDerCorput Real Finset

def saddlePoint (X c : ℝ) (q : ℤ) := (2 * √(X/q) - c)/4

theorem saddle_equation {X : ℝ} (c : ℝ) (hX : 0 < X) {q : ℤ} (hq : 0 < (q : ℝ)) :
    4*X / (4*saddlePoint X c q + c)^2 = q := by
  rw [show 4*saddlePoint X c q + c = 2 * √(X/q) by unfold saddlePoint; ring,
    mul_pow, Real.sq_sqrt (by positivity)]
  field_simp
  norm_num

theorem saddle_value {X : ℝ} (c : ℝ) (hX : 0 < X) {q : ℤ} (hq : 0 < (q : ℝ)) :
    X / (4*saddlePoint X c q + c) + q*saddlePoint X c q = √(X*q) - c/4*q := by
  have he : √(X*q) = q * √(X/q) := by
    rw [← sqrt_sq hq.le, ← sqrt_mul (by positivity)]
    congr 1
    rw [sqrt_sq hq.le]
    field_simp
  rw [show 4*saddlePoint X c q + c = 2 * √(X/q) by unfold saddlePoint; ring, he]
  have hsq := Real.sq_sqrt (show 0 ≤ X/q by positivity)
  have h₁ : X / (2 * √(X/q)) = q * √(X/q) / 2 := by
    apply (div_eq_iff (by positivity)).mpr
    rw [show q * √(X/q) / 2 * (2 * √(X/q)) = q * (√(X/q))^2 by ring, hsq]
    field_simp
  rw [h₁]
  unfold saddlePoint
  ring

theorem saddle_derivative {X : ℝ} (c : ℝ) (hX : 0 < X) {q : ℤ} (hq : 0 < (q : ℝ)) :
    HasDerivAt (fun x => X / (4*x+c)) (-(q : ℝ)) (saddlePoint X c q) := by
  let x := saddlePoint X c q
  have hn : 0 < 4*x + c := by
    dsimp [x, saddlePoint]
    linarith [show 0 < √(X/q) by positivity]
  have hd := (hasDerivAt_const x X).div (((hasDerivAt_id' x).const_mul 4).add_const c) hn.ne'
  convert hd using 1
  conv_lhs => rw [← saddle_equation c hX hq]
  unfold x
  ring

variable {T : ℝ} (b : Block T)

open scoped Classical in
/-- All the positive integer frequencies with saddle in the original clip. -/
def frequencies (X c : ℝ) : Finset ℤ :=
  (Icc 1 ⌊dualLength T b.p b.m⌋).filter (fun q => saddlePoint X c q ∈ b.interval)

def dualSum (X c : ℝ) : ℂ := ∑ q ∈ frequencies b X c,
  (saddleWeight X q : ℂ) * e (√(X*q) - c/4*q)

theorem dualLength_eq (hT : 4 ≤ T) : dualLength T b.p b.m = b.H*T/b.M^2 := by
  have ht : 0 < T := by linarith
  unfold dualLength
  rw [HT_eq b hT, M_eq b hT, ← rpow_mul_natCast ht.le, ← rpow_sub ht]
  congr 1
  push_cast
  ring

theorem saddle_range (hT : 4 ≤ T) {X c : ℝ}
    (hx : b.H*T ≤ X) (hX : X ≤ 2*(b.H*T)) (hc : |c| ≤ 1)
    {q : ℤ} (hq : 0 < q) (hs : saddlePoint X c q ∈ b.interval) :
    dualLength T b.p b.m / 32 ≤ (q : ℝ) ∧ (q : ℝ) ≤ dualLength T b.p b.m := by
  have ht : 0 < T := by linarith
  have hh : 0 < b.H := by linarith [b.Hge]
  have hm := M_ge b hT
  have hm' := b.Mpos
  have hu : 0 < b.H*T := by positivity
  have hp := hu.trans_le hx
  obtain ⟨hl,hr⟩ := b.inside hs
  have h₁ : 3*b.M ≤ 4*saddlePoint X c q + c := by linarith [(abs_le.mp hc).1]
  have h₂ : 4*saddlePoint X c q + c ≤ 9*b.M := by linarith [(abs_le.mp hc).2]
  have h₃ : 0 < 4*saddlePoint X c q + c := by linarith
  have h₄ := pow_le_pow_left₀ (by positivity) h₁ 2
  have h₅ := pow_le_pow_left₀ h₃.le h₂ 2
  rw [dualLength_eq b hT, ← saddle_equation c hp (show 0 < (q : ℝ) by exact_mod_cast hq)]
  constructor
  · rw [div_right_comm, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left h₅ hu.le, mul_le_mul_of_nonneg_right hx
      (sq_nonneg b.M), show 0 ≤ b.H*T*b.M^2 by positivity]
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left h₄ hu.le, mul_le_mul_of_nonneg_right hX
      (sq_nonneg b.M), show 0 ≤ b.H*T*b.M^2 by positivity]

theorem mem_frequencies (hT : 4 ≤ T) {X c : ℝ}
    (hx : b.H*T ≤ X) (hX : X ≤ 2*(b.H*T)) (hc : |c| ≤ 1) (q : ℤ) :
    q ∈ frequencies b X c ↔ 0 < q ∧ saddlePoint X c q ∈ b.interval := by
  simp only [frequencies, mem_filter, mem_Icc]
  constructor
  · rintro ⟨⟨h,_⟩,hs⟩
    exact ⟨by omega,hs⟩
  · rintro ⟨h,hs⟩
    exact ⟨⟨by omega, Int.le_floor.mpr (saddle_range b hT hx hX hc h hs).2⟩, hs⟩

theorem frequencies_consecutive {X c : ℝ} (hX : 0 < X) :
    Consecutive (frequencies b X c) := by
  have hm (i j : ℤ) (hi : 1 ≤ i) (hij : i ≤ j) :
      saddlePoint X c j ≤ saddlePoint X c i := by
    have hp : 0 < (i : ℝ) := by exact_mod_cast (show 0 < i by omega)
    unfold saddlePoint
    gcongr
  intro i j k hi hk hij hjk
  simp only [frequencies, mem_filter, mem_Icc] at hi hk ⊢
  exact ⟨⟨by omega,by omega⟩, b.connected.out hk.2 hi.2
    ⟨hm j k (by omega) hjk, hm i j hi.1.1 hij⟩⟩

/-- The full weighted dual sum has the required cancellation, including
when either endpoint of the original real clip is deleted. -/
theorem dualSum_bound (hT : 4 ≤ T) (h₁ : 4*b.m ≤ 3*b.p) (h₂ : 5*b.p ≤ 9*b.m)
    {X c : ℝ} (hx : b.H*T ≤ X) (hX : X ≤ 2*(b.H*T)) (hc : |c| ≤ 1) :
    ‖dualSum b X c‖ ≤ 128000 * T ^ (2*(1+h b.p b.m)/7) := by
  have ht : 0 < T := by linarith
  have hh : 0 < b.H := by linarith [b.Hge]
  have hp : 0 < X := (by positivity : 0 < b.H*T).trans_le hx
  rw [show 1+h b.p b.m = b.p+b.m by unfold h; ring]
  refine dual_weighted (by linarith) h₁ h₂ (by rwa [← HT_eq b hT]) (by rwa [← HT_eq b hT])
    _ (frequencies_consecutive b hp) ?_
  intro q hq
  obtain ⟨hq,hs⟩ := (mem_frequencies b hT hx hX hc q).mp hq
  exact saddle_range b hT hx hX hc hq hs

end GaussCircle.SmallH
