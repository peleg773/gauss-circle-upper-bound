module

public import GaussCircle.CubicExponentPair
public import GaussCircle.CubicDiscrepancy

/-! Verification of the exponent-pair hypotheses for the actual curve
k₀(l) = d (d √(Ta)/(8 l))^(2/3) in Lemma 8. -/

@[expose] public noncomputable section
namespace GaussCircle.Cubic

open Real VanDerCorput Finset

def power (c x : ℝ) := c*x^(-(2/3:ℝ))

private theorem derivative_size {M A x y p : ℝ} (hM : 0 < M) (hA : 0 < A)
    (hx : M/64 ≤ x) (hx' : x ≤ 501*M)
    (hy : A/10^6 ≤ y ∧ y ≤ 10^6*A)
    (hp : 1/10 ≤ p) (hp' : p ≤ 10) {n : ℕ} (hn : n ≤ 3) :
    A/(10^20*M^n) ≤ p*y/x^n ∧ p*y/x^n ≤ 10^20*A/M^n := by
  have h : 0 < x := by linarith
  have h' : 0 < y := by linarith [hy.1]
  have lo : M^n ≤ 10^9*x^n := by
    apply (pow_le_pow_left₀ hM.le (by linarith : M ≤ 64*x) n).trans
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right
      ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 64) hn).trans (by norm_num)) (by positivity)
  have hi : x^n ≤ 10^9*M^n := by
    apply (pow_le_pow_left₀ h.le hx' n).trans
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right
      ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 501) hn).trans (by norm_num)) (by positivity)
  have a : A/10^7 ≤ p*y := by linarith [mul_le_mul_of_nonneg_right hp h'.le, hy.1]
  have b : p*y ≤ 10^7*A := by linarith [mul_le_mul_of_nonneg_right hp' h'.le, hy.2]
  rw [div_le_div_iff₀ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
  constructor
  · linarith [mul_le_mul_of_nonneg_left hi hA.le,
      mul_le_mul_of_nonneg_right a (pow_nonneg hM.le n), mul_pos hA (pow_pos hM n)]
  · linarith [mul_le_mul_of_nonneg_left lo hA.le,
      mul_le_mul_of_nonneg_right b (pow_nonneg hM.le n), mul_pos hA (pow_pos h n)]

private theorem smooth_power {M A c : ℝ} (hm : 0 < M) (ha : 0 < A)
    (h : ∀ z : ℝ, M/64 ≤ z → z ≤ 501*M → A/10^6 ≤ power c z ∧ power c z ≤ 10^6*A) :
    Nonempty (Smooth M A (power c)) := by
  let p : ℝ := -(2/3)
  let g (x : ℝ) := c*p*x^(p-1)
  let h₂ (x : ℝ) := c*p*(p-1)*x^(p-1-1)
  let k (x : ℝ) := c*p*(p-1)*(p-1-1)*x^(p-1-1-1)
  refine ⟨⟨g, h₂, k, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro z hz
    unfold power g p
    rw [mul_assoc]
    exact (Real.hasDerivAt_rpow_const (Or.inl hz.ne')).const_mul _
  · intro z hz
    unfold g h₂
    rw [mul_assoc (c*p)]
    exact (Real.hasDerivAt_rpow_const (Or.inl hz.ne')).const_mul _
  · intro z hz
    unfold h₂ k
    rw [mul_assoc (c*p*(p-1))]
    exact (Real.hasDerivAt_rpow_const (Or.inl hz.ne')).const_mul _
  · intro z hz hz'
    have h0 : 0 < z := by linarith
    have e : -g z = (2/3)*power c z/z^1 := by
      unfold power g
      rw [Real.rpow_sub_one h0.ne']
      unfold p; ring
    rw [e, ← pow_one M]
    exact derivative_size hm ha hz hz' (h z hz hz') (by norm_num) (by norm_num) (by decide)
  · intro z hz hz'
    have h0 : 0 < z := by linarith
    have e : h₂ z = (10/9)*power c z/z^2 := by
      unfold power h₂
      rw [Real.rpow_sub_one h0.ne', Real.rpow_sub_one h0.ne']
      unfold p; ring
    rw [e]
    exact derivative_size hm ha hz hz' (h z hz hz') (by norm_num) (by norm_num) (by decide)
  · intro z hz hz'
    have h0 : 0 < z := by linarith
    have e : -k z = (80/27)*power c z/z^3 := by
      unfold power k
      rw [Real.rpow_sub_one h0.ne', Real.rpow_sub_one h0.ne', Real.rpow_sub_one h0.ne']
      unfold p; ring
    rw [e]
    exact derivative_size hm ha hz hz' (h z hz hz') (by norm_num) (by norm_num) (by decide)

namespace Box

variable {s : Box} {a : ℤ} {d l : ℝ}

/-- Size of q₀ on the full interval, enlarged by one for the last step. -/
theorem center_size (ha : a ∈ s.harmonics) (hd : 0 < d)
    (hl : d*s.Z/64 ≤ l) (hl' : l ≤ 501*(d*s.Z)) :
    s.U/10^6 ≤ center (coeff s.T a) d l ∧ center (coeff s.T a) d l ≤ 10^6*s.U := by
  have hz := s.Zpos
  have hu := s.Upos
  have ht := s.Tpos
  have hh := s.Hpos
  have ha' := a_pos ha
  have hc := c_pos ha
  have hp : 0 < l := by linarith [mul_pos hd hz]
  obtain ⟨h,h'⟩ := mem_harmonics.mp ha
  have lo : √(s.T*s.H) ≤ √(s.T*a) := sqrt_le_sqrt (by gcongr)
  have hi : √(s.T*a) ≤ 2*√(s.T*s.H) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, sq_sqrt (by positivity : 0 ≤ s.T*s.H), sq_sqrt (by positivity : 0 ≤ s.T*a)]
    nlinarith
  rw [s.scale] at lo hi
  have h₁ : (√s.U)^3/10000 ≤ d * coeff s.T a / l := by
    unfold coeff
    rw [le_div_iff₀ hp]
    linarith [mul_le_mul_of_nonneg_left lo hd.le,
      mul_le_mul_of_nonneg_right hl' (by positivity : 0 ≤ (√s.U)^3),
      show 0 < d*s.Z*(√s.U)^3 by positivity]
  have h₂ : d * coeff s.T a / l ≤ 100*(√s.U)^3 := by
    unfold coeff
    rw [div_le_iff₀ hp]
    linarith [mul_le_mul_of_nonneg_left hi hd.le,
      mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ (√s.U)^3),
      show 0 < d*s.Z*(√s.U)^3 by positivity]
  have hs : ((√s.U)^3)^2 = s.U^3 := by rw [← pow_mul, Nat.mul_comm, pow_mul, sq_sqrt hu.le]
  have he : center (coeff s.T a) d l ^ 3 = (d * coeff s.T a / l)^2 := by
    unfold center
    rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ d*coeff s.T a/l)]
    norm_num
  have pc := (center_spec hc hd hp).1
  constructor
  · apply (pow_le_pow_iff_left₀ (by positivity) pc.le (by decide : 3 ≠ 0)).mp
    rw [he]
    apply le_trans _ (pow_le_pow_left₀ (by positivity) h₁ 2)
    rw [div_pow, div_pow, hs]
    linarith [pow_pos hu 3]
  · apply (pow_le_pow_iff_left₀ pc.le (by positivity) (by decide : 3 ≠ 0)).mp
    rw [he]
    apply (pow_le_pow_left₀ (by positivity) h₂ 2).trans
    rw [mul_pow, mul_pow (10^6:ℝ), hs]
    linarith [pow_pos hu 3]

theorem window_sum {v B : ℝ} (ha : a ∈ s.harmonics) (hd : 0 < d) (hv : 0 < v)
    (hb : 1 ≤ B) (hm : d*s.Z ≤ B^2) (h₁ : d*s.Z ≤ v*d*s.U*B)
    (h₂ : v*d*s.U*(d*s.Z)^3 ≤ B^6) :
    ‖∑ i ∈ s.window d, e (v*(d*center (coeff s.T a) d i))‖ ≤ 10^49*B := by
  let c := v*d*(d*coeff s.T a)^(2/3:ℝ)
  have hM := mul_pos hd s.Zpos
  have hA := mul_pos (mul_pos hv hd) s.Upos
  have hp (x : ℝ) (hx : 0 < x) : power c x = v*(d*center (coeff s.T a) d x) := by
    unfold power c center
    rw [Real.div_rpow (mul_pos hd (c_pos ha)).le hx.le, Real.rpow_neg hx.le]
    ring
  obtain ⟨sm⟩ := smooth_power (c := c) hM hA (by
    intro x hx hx'
    rw [hp x (by linarith)]
    obtain ⟨u,w⟩ := center_size ha hd hx hx'
    constructor <;> linarith [mul_le_mul_of_nonneg_left u (mul_pos hv hd).le,
      mul_le_mul_of_nonneg_left w (mul_pos hv hd).le])
  have hin : Inside (d*s.Z) (s.window d) := by
    intro i hi
    obtain ⟨u,w⟩ := mem_integers.mp hi
    exact ⟨u, by linarith⟩
  have hc : Consecutive (s.window d) := by
    intro i j k hi hk hij hjk
    exact mem_Icc.mpr ⟨(mem_Icc.mp hi).1.trans hij, hjk.trans (mem_Icc.mp hk).2⟩
  apply le_trans _ (exponent_pair sm hin hc hM hA hb hm h₁ h₂)
  apply le_of_eq
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [sample, hp i (by linarith [(hin i hi).1])]

end Box
end GaussCircle.Cubic
