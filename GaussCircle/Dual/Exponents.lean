module

public import GaussCircle.Dual.Population
public import GaussCircle.Dual.Power

/-! Bound the three terms of the sieve on the actual rectangle,
retaining the common constant in the arithmetic pair estimate. -/
set_option maxHeartbeats 800000
@[expose] public noncomputable section
namespace GaussCircle.Dual

def ratioConstant (A : ℝ) := A/((1/2)^2)
def bracketConstant (A : ℝ) :=
  (fifthConstant * ratioConstant A)^(1/30:ℝ) +
  (deltaConstant^(5/6:ℝ) * ratioConstant A)^(1/22:ℝ) +
  (fifthConstant * deltaConstant * ratioConstant A / 1)^(1/42:ℝ)

theorem ratio_size {T p η L A B : ℝ} (ht : 0 < T) (hal : T^(2*p-1)/2 ≤ L)
    (ha : 0 < A) (hb : 0 ≤ B) (hpairs : B ≤ A*T^(2*p-1+η)) :
    Size T (B/L^2) (ratioConstant A) (1-2*p+η) := by
  have bl : (1/2)^2*T^((2*p-1)*2) ≤ L^2 := by
    rw [Real.rpow_mul ht.le, Real.rpow_two, ← mul_pow]
    apply pow_le_pow_left₀ (by positivity) (by linarith)
  have h : Size T B A (2*p-1+η) := ⟨hb,ha,hpairs⟩
  have h' := h.div_lower ht (by norm_num) bl
  rwa [show 2*p-1+η-(2*p-1)*2 = 1-2*p+η by ring] at h'

theorem bracket {T p m η L A B : ℝ} (ht : 1 ≤ T) (hl : 0.639 ≤ p)
    (hu : p ≤ 9/14) (hm : m ≤ 1/2) (he : 0 ≤ η)
    (hal : T^(2*p-1)/2 ≤ L) (ha : 0 < A) (hb : 0 ≤ B)
    (hpairs : B ≤ A*T^(2*p-1+η)) :
    Size T (Sieve.discreteTerms (sixthLength T p m) (D T p m) (delta T p m) B L)
      (bracketConstant A) (sievePower p m-p/2+η) := by
  let J := sixthLength T p m
  have ht' : 0 < T := by linarith
  have h₁ := ratio_size ht' hal ha hb hpairs
  have h₂ : Size T (D T p m) fifthConstant (d₅ p m) :=
    ⟨by unfold D; positivity, by norm_num [fifthConstant], (width_eq ht' p m).le⟩
  have h₃ : Size T (delta T p m) deltaConstant (d₆ p) :=
    ⟨by unfold delta D'; positivity,by norm_num [deltaConstant],delta_bound ht (by linarith) hu hm⟩
  have h₄ : 1 * T^((ξ p-m)*6) ≤ (J:ℝ)^6 := by
    rw [one_mul, Real.rpow_mul ht'.le, Real.rpow_ofNat]
    exact pow_le_pow_left₀ (by positivity) (sixth_bounds ht (by linarith) hm).2.1 6
  have h30 := (h₂.mul h₁ ht').pow ht' (by norm_num : (0:ℝ) ≤ 1/30)
  have h22 := ((h₃.pow ht' (by norm_num : (0:ℝ) ≤ 5/6)).mul h₁ ht').pow ht'
    (by norm_num : (0:ℝ) ≤ 1/22)
  have h42 := ((((h₂.mul h₃ ht').mul h₁ ht').div_lower ht' (by norm_num) h₄)).pow ht'
    (by norm_num : (0:ℝ) ≤ 1/42)
  have hj : (D T p m * delta T p m * B) / ((J:ℝ)^6 * L^2) =
      (D T p m * delta T p m * (B/L^2)) / (J:ℝ)^6 := by ring
  unfold Sieve.discreteTerms
  rw [hj, mul_div_assoc (D T p m) B, mul_div_assoc ((delta T p m)^(5/6:ℝ)) B]
  refine ((h30.weaken ht ?_).add (h22.weaken ht ?_)).add (h42.weaken ht ?_)
  · have h := (le_max_left ((1+9*p+5*m)/30) ((1+9*p+5*d₆ p/6)/22)).trans
      (le_max_left _ (max ((1+10*p+11*m)/42) (ξ p-p/2)))
    unfold d₅ sievePower
    linarith
  · have h := (le_max_right ((1+9*p+5*m)/30) ((1+9*p+5*d₆ p/6)/22)).trans
      (le_max_left _ (max ((1+10*p+11*m)/42) (ξ p-p/2)))
    unfold sievePower
    linarith
  · have h := (le_max_left ((1+10*p+11*m)/42) (ξ p-p/2)).trans
      (le_max_right (max ((1+9*p+5*m)/30) ((1+9*p+5*d₆ p/6)/22)) _)
    unfold sievePower d₅ d₆ at *
    linarith

end GaussCircle.Dual
