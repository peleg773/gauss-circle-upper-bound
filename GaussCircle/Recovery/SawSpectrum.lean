/-
Adapted from Marcin Bartosiak's gauss-circle-23-74 (Apache-2.0).
Modified for this project (module paths and Lean version). See PROVENANCE.md.
-/
module

public import GaussCircle.Recovery.SharpFourier
public import GaussCircle.Recovery.CommonPrime.FejerCoefficients
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic.Abel
public import Mathlib.MeasureTheory.Function.Floor

set_option maxHeartbeats 2000000
@[expose] public section

noncomputable section
namespace ShortShift.Revision04.SawSpectrum
open Finset CommonPrime SharpFourier intervalIntegral MeasureTheory

def coeff (k : ℤ) : ℂ := 1/(-2*Real.pi*Complex.I*k)

theorem saw_periodic : Function.Periodic saw 1 := by
  intro u
  change Int.fract (u+1)-1/2 = Int.fract u - 1/2
  rw [Int.fract_add_one]

/-- The sign convention uses e(-kx) when taking the coefficient of e(kx). -/
theorem saw_coefficient (k : ℤ) :
    (∫ x : ℝ in 0..1, (saw x : ℂ)*osc (-k*x)) = coeff k := by
  rw [integral_congr_Ioo_of_le (g := fun x : ℝ ↦ ((x:ℂ)-1/2)*osc (-k*x)) (by norm_num)]
  · by_cases hk : k=0
    · subst k
      simp [coeff,osc]
      rw [integral_sub (by apply Continuous.intervalIntegrable; fun_prop) intervalIntegrable_const]
      rw [intervalIntegral.integral_ofReal (f := fun x ↦ x)]
      norm_num [integral_id]
    · let c : ℂ := -2*Real.pi*Complex.I*k
      have hc : c ≠ 0 := by dsimp [c]; simp [Real.pi_ne_zero,hk]
      let E (x : ℝ) := osc (-k*x)
      have defE (x : ℝ) : E x = Complex.exp ((x:ℂ)*c) := by
        dsimp [E,osc,c]; push_cast; congr 1; ring
      have derE (x : ℝ) : HasDerivAt E (E x*c) x := by
        simp_rw [funext defE]
        simpa using (((hasDerivAt_id x).ofReal_comp.mul_const c).cexp)
      let U (x : ℝ) := (x:ℂ)-1/2
      have derU (x : ℝ) : HasDerivAt U 1 x := by
        simpa [U] using (hasDerivAt_id x).ofReal_comp.sub_const (1/2:ℂ)
      have IntE : IntervalIntegrable E volume 0 1 :=
        (continuous_iff_continuousAt.mpr (fun x ↦ (derE x).continuousAt)).intervalIntegrable ..
      have byparts := integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
        (fun x _ ↦ (derU x).continuousAt.continuousWithinAt) (fun x _ ↦ (derE x).continuousAt.continuousWithinAt)
        (fun x _ ↦ derU x) (fun x _ ↦ derE x) intervalIntegrable_const (IntE.mul_const c)
      have zE : (∫ x : ℝ in 0..1, E x) = 0 := by
        simpa [E,hk] using integral_osc_int (-k) 0
      have E₀ : E 0 = 1 := by simp [E,osc]
      have E₁ : E 1 = 1 := by simpa [E] using osc_int (-k)
      simp only [one_mul, E₁, E₀, mul_one, zE, sub_zero, ← mul_assoc,
        intervalIntegral.integral_mul_const] at byparts
      change (∫ x : ℝ in 0..1, U x * E x) = 1/c
      apply (eq_div_iff hc).2
      rw [byparts]
      simp [U]
  · intro x hx
    have hf := Int.floor_eq_zero_iff.mpr ⟨hx.1.le,hx.2⟩
    simp [saw,hf]

private theorem saw_mode (k : ℤ) (u : ℝ) :
    (∫ v : ℝ in (-(1/2:ℝ))..(1/2:ℝ), (saw (u-v):ℂ)*osc (k*v)) =
      coeff k*osc (k*u) := by
  let g (x : ℝ) := (saw x:ℂ)*osc (-k*x)
  have per : Function.Periodic g 1 := by
    intro x
    dsimp [g]
    rw [saw_periodic x, show -(k:ℝ)*(x+1) = -(k:ℝ)*x + ((-k:ℤ):ℝ) by push_cast; ring,
      osc_add,osc_int,mul_one]
  have hg (v : ℝ) : (saw (u-v):ℂ)*osc (k*v) = g (u-v)*osc (k*u) := by
    dsimp [g]
    rw [mul_assoc, ← osc_add]
    congr 2
    ring
  simp_rw [hg]
  rw [intervalIntegral.integral_mul_const, integral_comp_sub_left]
  congr 1
  rw [show u-(-(1/2:ℝ)) = (u-1/2)+1 by ring, per.intervalIntegral_add_eq _ 0]
  simpa [g] using saw_coefficient k

private theorem sigInt (k : ℤ) (u a b : ℝ) :
    IntervalIntegrable (fun v : ℝ ↦ (saw (u-v):ℂ)*osc (k*v)) volume a b := by
  have h : IntervalIntegrable (fun _ : ℝ ↦ (1:ℝ)) volume a b := intervalIntegrable_const
  apply intervalIntegrable_iff.mpr
  apply (intervalIntegrable_iff.mp h).mono'
  · apply Measurable.aestronglyMeasurable
    unfold saw osc
    fun_prop
  · refine ae_of_all _ (fun v ↦ ?_)
    simp only [norm_mul, osc_norm, mul_one, Complex.norm_real, Real.norm_eq_abs]
    dsimp [saw]
    rw [abs_le]
    constructor <;> linarith [Int.fract_nonneg (u-v), Int.fract_lt_one (u-v)]

theorem convolved_spectrum (L : ℕ) (u : ℝ) :
    ((∫ v : ℝ in (-(1/2:ℝ))..(1/2:ℝ), fejerKernel L v * saw (u-v) : ℝ) : ℂ) =
      ∑ k ∈ frequencies L, (fejerFactor L k:ℂ)*(coeff k*osc (k*u)) := by
  rw [← intervalIntegral.integral_ofReal]
  simp_rw [Complex.ofReal_mul, fejer_fourier, sum_mul]
  have move (v : ℝ) (k : ℤ) :
      (fejerFactor L k:ℂ)*osc (k*v)*(saw (u-v):ℂ) =
        (fejerFactor L k:ℂ)*((saw (u-v):ℂ)*osc (k*v)) := by ring
  simp_rw [move]
  rw [intervalIntegral.integral_finsetSum]
  · apply sum_congr rfl
    intro k _
    rw [intervalIntegral.integral_const_mul, saw_mode]
  · intro k _
    exact (sigInt k u _ _).const_mul _

theorem sum_symmetric {G : Type*} [AddCommMonoid G] (L : ℕ) (g : ℤ → G) :
    ∑ k ∈ frequencies L, g k = g 0 +
      ∑ j ∈ range L, (g ((j+1:ℕ):ℤ) + g (-((j+1:ℕ):ℤ))) := by
  induction L with
  | zero => simp [frequencies]
  | succ n ih =>
    have sets : frequencies (n+1) =
        insert ((n+1:ℕ):ℤ) (insert (-((n+1:ℕ):ℤ)) (frequencies n)) := by
      ext k
      simp only [frequencies, mem_insert, mem_Icc, Nat.cast_add_one]
      omega
    rw [sets, sum_insert, sum_insert, ih, sum_range_succ]
    · abel
    · simp [frequencies]
    · simp [frequencies]; omega

def sineWeight (L j : ℕ) : ℝ := fejerFactor L j/(Real.pi*j)

theorem fejerFactor_antitone (L : ℕ) : Antitone (fun j : ℕ ↦ fejerFactor L j) := by
  intro i j h
  unfold fejerFactor
  simp only [Int.natAbs_natCast]
  exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.sub_le_sub_left h L) (by positivity)

theorem sineWeight_nonneg (L j : ℕ) : 0 ≤ sineWeight L j := by
  exact div_nonneg (fejerFactor_bounds ..).1 (by positivity)

theorem sineWeight_antitone (L : ℕ) : Antitone (fun j : ℕ ↦ sineWeight L (max 1 j)) := by
  intro i j hij
  have hj : max 1 i ≤ max 1 j := max_le_max_left 1 hij
  have hi : 0 < (max 1 i:ℕ) := Nat.zero_lt_of_lt (le_max_left 1 i)
  apply div_le_div₀ (fejerFactor_bounds ..).1 (fejerFactor_antitone L hj) (by positivity)
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hj) Real.pi_pos.le

theorem sineWeight_size (L j : ℕ) (hj : 0 < j) : sineWeight L j * j ≤ 1 := by
  have pos : 0 < (j:ℝ) := by exact_mod_cast hj
  unfold sineWeight
  calc
    _ = fejerFactor L j / Real.pi := by field_simp
    _ ≤ 1 := (div_le_one Real.pi_pos).2 ((fejerFactor_bounds ..).2.trans (by linarith [Real.two_le_pi]))

private theorem negative_weight (L : ℕ) (k : ℤ) : fejerFactor L (-k) = fejerFactor L k := by
  simp only [fejerFactor,Int.natAbs_neg]

private theorem negative_osc (k : ℤ) (u : ℝ) :
    osc ((-k:ℤ)*u) = star (osc ((k:ℝ)*u)) := by rw [Int.cast_neg,neg_mul,osc_neg]

private theorem sine_pair (L : ℕ) {k : ℤ} (hk : k ≠ 0) (u : ℝ) :
    ((fejerFactor L k:ℂ)*(coeff k*osc (k*u)) +
      (fejerFactor L (-k):ℂ)*(coeff (-k)*osc ((-k:ℤ)*u))).re =
      -((fejerFactor L k/(Real.pi*(k:ℝ))) • osc ((k:ℝ)*u)).im := by
  have cp : coeff k = ((1/(2*Real.pi*(k:ℝ)):ℝ):ℂ)*Complex.I := by
    unfold coeff
    push_cast
    field_simp [Real.pi_ne_zero,hk]
    ring_nf
    simp
  have cn : coeff (-k) = -coeff k := by simp only [coeff,Int.cast_neg,mul_neg,div_neg]
  rw [negative_weight,negative_osc,cn,cp]
  simp only [Complex.add_re,Complex.mul_re,Complex.mul_im,Complex.neg_re,Complex.neg_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,Complex.star_def,
    Complex.conj_re,Complex.conj_im,Complex.smul_im,smul_eq_mul]
  field_simp [Real.pi_ne_zero,hk]
  ring

theorem convolved_sines (L : ℕ) (u : ℝ) :
    (∫ v : ℝ in (-(1/2:ℝ))..(1/2:ℝ), fejerKernel L v * saw (u-v)) =
      -(∑ j ∈ range L, sineWeight L (j+1) • osc (((j+1:ℕ):ℝ)*u)).im := by
  have eq := congrArg Complex.re (convolved_spectrum L u)
  rw [sum_symmetric] at eq
  have pair (j : ℕ) : let k : ℤ := (j+1:ℕ)
      ((fejerFactor L k:ℂ)*(coeff k*osc (k*u)) +
        (fejerFactor L (-k):ℂ)*(coeff (-k)*osc ((-k:ℤ)*u))).re =
      -(sineWeight L (j+1) • osc (((j+1:ℕ):ℝ)*u)).im := by
    dsimp only
    simpa only [sineWeight,Int.cast_natCast] using sine_pair L (k := (j+1:ℕ)) (by omega) u
  have h0 : (fejerFactor L (0:ℤ):ℂ)*(coeff 0*osc (((0:ℤ):ℝ)*u)) = 0 := by simp [coeff]
  rw [h0,zero_add,Complex.re_sum] at eq
  simpa only [Complex.ofReal_re,pair,sum_neg_distrib,Complex.im_sum] using eq

theorem fejer_cosines (L : ℕ) (hL : 0 < L) (u : ℝ) :
    fejerKernel L u = 1 +
      2*(∑ j ∈ range L, fejerFactor L (j+1:ℕ) • osc (((j+1:ℕ):ℝ)*u)).re := by
  have eq := congrArg Complex.re (fejer_fourier L u)
  rw [sum_symmetric] at eq
  have pair (j : ℕ) : let k : ℤ := (j+1:ℕ)
      ((fejerFactor L k:ℂ)*osc (k*u) + (fejerFactor L (-k):ℂ)*osc ((-k:ℤ)*u)).re =
      2*(fejerFactor L (j+1:ℕ) • osc (((j+1:ℕ):ℝ)*u)).re := by
    dsimp only
    rw [negative_weight,negative_osc]
    simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      Complex.star_def,Complex.conj_re,Complex.smul_re,smul_eq_mul,Int.cast_natCast,zero_mul,sub_zero]
    ring
  have h0 : (fejerFactor L (0:ℤ):ℂ)*osc (((0:ℤ):ℝ)*u) = 1 := by simp [fejerFactor,hL.ne',osc]
  rw [h0,Complex.add_re,Complex.re_sum] at eq
  simpa only [Complex.ofReal_re,Complex.one_re,pair,← mul_sum,Complex.re_sum] using eq

end ShortShift.Revision04.SawSpectrum
