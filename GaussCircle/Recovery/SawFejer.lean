/-
Adapted from Marcin Bartosiak's gauss-circle-23-74 (Apache-2.0).
Modified for this project (module paths and Lean version). See PROVENANCE.md.
-/
module

public import GaussCircle.Recovery.CommonPrime.FejerMoment
public import GaussCircle.Recovery.SharpFourier
public import Mathlib.Data.Nat.Find
public import Mathlib.MeasureTheory.Function.Floor

set_option maxHeartbeats 2000000
@[expose] public section

noncomputable section
namespace ShortShift.Revision04.Fejer
open CommonPrime MeasureTheory Finset Set intervalIntegral
open SharpFourier

/-- Centered Fejér convolution of the saw taking the value -1/2 at an integer. -/
def sawConvolution (L : ℕ) (u : ℝ) : ℝ :=
  ∫ v in (-(1/2:ℝ))..(1/2:ℝ), fejerKernel L v * saw (u-v)

theorem saw_abs (u : ℝ) : |saw u| ≤ 1/2 := by
  rw [saw, abs_le]
  constructor <;> linarith [Int.floor_le u, Int.lt_floor_add_one u]

theorem saw_measurable : Measurable saw := by unfold saw; fun_prop

theorem saw_mul_kernel_integrable (L : ℕ) (u a b : ℝ) :
    IntervalIntegrable (fun v ↦ fejerKernel L v * saw (u-v)) volume a b := by
  apply ((fejer_continuous L).intervalIntegrable a b).mono_fun'
  · exact ((fejer_continuous L).measurable.mul
      (saw_measurable.comp (measurable_const.sub measurable_id))).aestronglyMeasurable
  · filter_upwards with v
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (fejer_nonneg L v)]
    simpa using mul_le_mul_of_nonneg_left (show |saw (u-v)| ≤ 1 by linarith [saw_abs (u-v)])
      (fejer_nonneg L v)

/-- Multiplication by the distance to the discontinuities costs at most one
    displacement, including when the base point itself is an integer. -/
theorem saw_displacement (u v : ℝ) :
    |saw u - saw (u-v)| ≤ 1 ∧ |saw u - saw (u-v)| * integerDistance u ≤ |v| := by
  have tr : |saw u - saw (u-v)| ≤ |saw u| + |saw (u-v)| := by
    simpa only [Real.norm_eq_abs] using norm_sub_le (saw u) (saw (u-v))
  have one := tr.trans (add_le_add (saw_abs u) (saw_abs (u-v)))
  have he : |saw u - saw (u-v)| ≤ 1 := by linarith only [one]
  refine ⟨he,?_⟩
  have hd : 0 ≤ integerDistance u := abs_nonneg _
  by_cases hn : |v| < integerDistance u
  · have hs : integerDistance u = min (Int.fract u) (1-Int.fract u) := abs_sub_round_eq_min u
    have h₁ := hn.trans_le (hs.trans_le (min_le_left _ _))
    have h₂ := hn.trans_le (hs.trans_le (min_le_right _ _))
    change |v| < u-(⌊u⌋:ℝ) at h₁
    change |v| < 1-(u-(⌊u⌋:ℝ)) at h₂
    have hf : ⌊u-v⌋ = ⌊u⌋ := Int.floor_eq_iff.mpr ⟨by linarith [le_abs_self v],
      by linarith [neg_abs_le v]⟩
    have hv : saw u - saw (u-v) = v := by rw [saw,saw,hf]; ring
    have hdist : integerDistance u ≤ 1 := by
      change |u-(round u:ℝ)| ≤ 1
      linarith only [abs_sub_round u]
    rw [hv]
    simpa using mul_le_mul_of_nonneg_left hdist (abs_nonneg v)
  · exact (show |saw u - saw (u-v)| * integerDistance u ≤ integerDistance u by
      simpa using mul_le_mul_of_nonneg_right he hd).trans (le_of_not_gt hn)

theorem saw_convolution_error (L : ℕ) (hL : 2 ≤ L) (u : ℝ) :
    |saw u - sawConvolution L u| ≤ 1 ∧
      |saw u - sawConvolution L u| * integerDistance u ≤ 2*(1+Real.log L)/L := by
  let a := (-(1/2:ℝ))
  let b := (1/2:ℝ)
  have hab : a ≤ b := by norm_num [a,b]
  have mass : (∫ v in a..b, fejerKernel L v) = 1 := by
    rw [show b=a+1 by norm_num [a,b]]
    exact fejer_mass (show 0<L by omega) a
  let E (v : ℝ) := fejerKernel L v * (saw u - saw (u-v))
  have kernelI := (fejer_continuous L).intervalIntegrable (μ := volume) a b
  have EI : IntervalIntegrable E volume a b := by
    simpa only [E,mul_sub] using (kernelI.mul_const (saw u)).sub (saw_mul_kernel_integrable L u a b)
  have eqn : saw u - sawConvolution L u = ∫ v in a..b, E v := by
    simp only [E,mul_sub]
    rw [intervalIntegral.integral_sub (kernelI.mul_const _) (saw_mul_kernel_integrable L u a b),
      intervalIntegral.integral_mul_const,mass,one_mul]; rfl
  have bound := intervalIntegral.abs_integral_le_integral_abs (f := E) (μ := volume) hab
  have absE (v : ℝ) : |E v| = fejerKernel L v * |saw u - saw (u-v)| := by
    dsimp only [E]
    rw [abs_mul,abs_of_nonneg (fejer_nonneg L v)]
  rw [eqn]
  constructor
  · apply bound.trans
    rw [← mass]
    apply intervalIntegral.integral_mono_on hab EI.abs kernelI
    intro v _
    rw [absE]
    simpa using mul_le_mul_of_nonneg_left (saw_displacement u v).1 (fejer_nonneg L v)
  · have hd : 0 ≤ integerDistance u := abs_nonneg _
    apply (mul_le_mul_of_nonneg_right bound hd).trans
    rw [← intervalIntegral.integral_mul_const]
    apply le_trans _ (fejer_first_moment hL)
    apply intervalIntegral.integral_mono_on hab (EI.abs.mul_const _)
      ((continuous_abs.mul (fejer_continuous L)).intervalIntegrable a b)
    intro v _
    change |E v| * integerDistance u ≤ |v| * fejerKernel L v
    rw [absE,mul_assoc,mul_comm |v|]
    exact mul_le_mul_of_nonneg_left (saw_displacement u v).2 (fejer_nonneg L v)

/-- All the phases of the Fejér polynomial lie within an arc of angle π/4. -/
theorem fejer_near {K : ℕ} (hK : 0 < K) {u : ℝ} (h : 8*(K:ℝ)*integerDistance u ≤ 1) :
    (K:ℝ)/4 ≤ fejerKernel K u := by
  let y := u - (round u : ℝ)
  have hd : 0 ≤ integerDistance u := abs_nonneg _
  have per : osc u = osc y := by
    calc
      osc u = osc (y+(round u:ℝ)) := by dsimp [y]; rw [sub_add_cancel]
      _ = _ := by rw [osc_add,osc_int,mul_one]
  have term (i : ℕ) (hi : i ∈ range K) : (1/2:ℝ) ≤ (osc (i*u)).re := by
    have hiK : (i:ℝ) ≤ K := by exact_mod_cast (mem_range.mp hi).le
    have ix := mul_le_mul_of_nonneg_right hiK hd
    have θ : |(2*Real.pi)*((i:ℝ)*y)| ≤ Real.pi/3 := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2*Real.pi), abs_mul,
        abs_of_nonneg (Nat.cast_nonneg i)]
      change (2*Real.pi)*((i:ℝ)*integerDistance u) ≤ Real.pi/3
      nlinarith only [mul_le_mul_of_nonneg_left (show 8*(i:ℝ)*integerDistance u ≤ 1 by
        linarith only [ix,h]) Real.pi_pos.le, Real.pi_pos]
    have e : osc (i*u) = Complex.exp ((((2*Real.pi)*((i:ℝ)*y):ℝ):ℂ)*Complex.I) := by
      rw [osc_nat_mul,per,← osc_nat_mul]
      unfold osc
      push_cast
      congr 1
      ring
    rw [e,Complex.exp_ofReal_mul_I_re,← Real.cos_abs,← Real.cos_pi_div_three]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) θ
  have lower : (K:ℝ)/2 ≤ (fejerPoly K u).re := by
    calc
      _ = ∑ _ ∈ range K, (1/2:ℝ) := by simp; ring
      _ ≤ ∑ i ∈ range K, (osc (i*u)).re := sum_le_sum term
      _ = _ := by simp [fejerPoly,Complex.re_sum]
  have nrm := lower.trans (Complex.re_le_norm _)
  have kp : 0 < (K:ℝ) := by exact_mod_cast hK
  rw [fejerKernel,le_div_iff₀ kp]
  nlinarith only [sq_nonneg (‖fejerPoly K u‖-(K:ℝ)/2),
    mul_le_mul_of_nonneg_left nrm kp.le]

/-- Every dyadic scale in the positive majorant has nonnegative Fourier
    weights. Taking m = floor(log₂ L) keeps its frequencies below L. -/
theorem saw_dyadic_majorant (L m : ℕ) (hL : 2 ≤ L) (cap : (L:ℝ) ≤ 2*(2:ℝ)^m) (u : ℝ) :
    |saw u - sawConvolution L u| ≤
      128*(1+Real.log L)/(L:ℝ) * ∑ j ∈ range (m+1), fejerKernel (2^j) u := by
  classical
  let E := |saw u - sawConvolution L u|
  let d := integerDistance u
  let B := 1+Real.log L
  let S := ∑ j ∈ range (m+1), fejerKernel (2^j) u
  have lp : 0 < (L:ℝ) := by exact_mod_cast (show 0<L by omega)
  have bp : 1 ≤ B := by dsimp [B]; linarith [Real.log_nonneg (show 1 ≤ (L:ℝ) by exact_mod_cast (show 1≤L by omega))]
  have ep : 0 ≤ E := abs_nonneg _
  obtain ⟨ones,dist⟩ := saw_convolution_error L hL u
  change E ≤ 1 at ones
  change E*d ≤ 2*B/L at dist
  have moment := (le_div_iff₀ lp).mp dist
  have oneTerm (j : ℕ) (hj : j ≤ m) : fejerKernel (2^j) u ≤ S := by
    apply single_le_sum (f := fun i ↦ fejerKernel (2^i) u) (fun i _ ↦ fejer_nonneg _ _)
    exact mem_range.mpr (by omega)
  have s₁ : 1 ≤ S := by
    simpa [fejerKernel,fejerPoly,osc] using oneTerm 0 (Nat.zero_le m)
  have finish (est : E*(L:ℝ) ≤ 128*B*S) : E ≤ 128*B/L*S := by
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ lp).mpr est
  apply finish
  by_cases small : 8*d ≤ 1
  · let P (i : ℕ) := 8*(2:ℝ)^i*d ≤ 1
    let j := Nat.findGreatest P m
    have hj : j ≤ m := Nat.findGreatest_le _
    have good : P j := Nat.findGreatest_spec (Nat.zero_le m) (by simpa [P] using small)
    have sj : (2:ℝ)^j/4 ≤ S := by
      apply le_trans _ (oneTerm j hj)
      have hgood : 8*(↑(2^j:ℕ):ℝ)*integerDistance u ≤ 1 := by
        simpa only [Nat.cast_pow,Nat.cast_ofNat] using good
      simpa only [Nat.cast_pow,Nat.cast_ofNat] using fejer_near (by positivity : 0 < (2:ℕ)^j) hgood
    by_cases hjm : j = m
    · have hL₁ : (L:ℝ) ≤ 8*S := by rw [← hjm] at cap; linarith only [cap,sj]
      calc
        _ ≤ (L:ℝ) := by simpa using mul_le_mul_of_nonneg_right ones lp.le
        _ ≤ 8*S := hL₁
        _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right bp (show 0 ≤ S by linarith), s₁]
    · have bad : ¬P (j+1) := Nat.findGreatest_is_greatest (show j < j+1 by omega) (by omega)
      have grow : 1 ≤ 16*(2:ℝ)^j*d := by
        unfold P at bad
        rw [pow_succ] at bad
        linarith
      have m₁ := mul_le_mul_of_nonneg_left grow (mul_nonneg ep lp.le)
      have m₂ := mul_le_mul_of_nonneg_left moment (show 0 ≤ 16*(2:ℝ)^j by positivity)
      have m₃ := mul_le_mul_of_nonneg_left sj (show 0 ≤ 128*B by linarith)
      nlinarith only [m₁,m₂,m₃]
  · have m₁ := mul_le_mul_of_nonneg_left (show 1 ≤ 8*d by linarith) (mul_nonneg ep lp.le)
    have m₂ := mul_le_mul_of_nonneg_left s₁ (show 0 ≤ 128*B by linarith)
    nlinarith only [m₁,m₂,moment,bp]

end ShortShift.Revision04.Fejer
