module

public import GaussCircle.Dual.PairCurvature
public import GaussCircle.Dual.PairCutoff

/-! The Legendre transform in [C, (4.14)–(4.15)].  On the positive quadrant
the parameter s = (1+t/v)^(1/8)-1 gives D = (v+t)/s^8 and h* = A/s^9.
Differentiation in t uses these expressions on a neighborhood of each point. -/

@[expose] public noncomputable section
namespace GaussCircle.Dual.Pair
open Real

variable {T k n v t : ℝ}

/-- The factor depending only on the frequencies in [C, (4.14)]. -/
def legendreD (v t : ℝ) :=
  (v^(-(1/8):ℝ) - (v+t)^(-(1/8):ℝ))^(-8:ℤ)

def stationaryRatio (v t : ℝ) := (1+t/v)^(1/8:ℝ)-1

def stationaryPoint (T k n v t : ℝ) := shiftAmplitude T k n / stationaryRatio v t ^ 9

theorem stationaryRatio_pos (vp : 0 < v) (tp : 0 < t) : 0 < stationaryRatio v t :=
  sub_pos.mpr (Real.one_lt_rpow (lt_add_of_pos_right 1 (div_pos tp vp)) (by norm_num))

theorem stationaryRatio_pow (vp : 0 < v) (tp : 0 < t) :
    v*(1+stationaryRatio v t)^8 = v+t := by
  have hp : 0 < 1+t/v := by positivity
  unfold stationaryRatio
  rw [add_sub_cancel, ← Real.rpow_mul_natCast hp.le]
  norm_num
  field_simp

theorem legendreD_eq (vp : 0 < v) (tp : 0 < t) :
    legendreD v t = (v+t)/stationaryRatio v t ^ 8 := by
  have hp := add_pos vp tp
  have root : ((v+t)^(1/8:ℝ))^8 = v+t := by
    rw [← Real.rpow_mul_natCast hp.le]
    norm_num
  have gap : v^(-(1/8):ℝ) - (v+t)^(-(1/8):ℝ) =
      stationaryRatio v t/(v+t)^(1/8:ℝ) := by
    unfold stationaryRatio
    rw [Real.rpow_neg vp.le, Real.rpow_neg hp.le, show 1+t/v = (v+t)/v by field_simp,
      Real.div_rpow hp.le vp.le]
    field_simp
  unfold legendreD
  rw [gap, zpow_neg, zpow_ofNat, div_pow, root, inv_div]

theorem legendreD_pos (vp : 0 < v) (tp : 0 < t) : 0 < legendreD v t := by
  rw [legendreD_eq vp tp]
  exact div_pos (add_pos vp tp) (pow_pos (stationaryRatio_pos vp tp) _)

theorem stationaryRatio_jet (vp : 0 < v) (tp : 0 < t) :
    HasDerivAt (stationaryRatio v) ((1+stationaryRatio v t)/(8*(v+t))) t := by
  have hp : 0 < 1+t/v := by positivity
  have d := ((((hasDerivAt_id' t).div_const v).const_add 1).rpow_const
    (p := 1/8) (Or.inl hp.ne')).sub_const 1
  convert d using 1
  · rfl
  change (1+((1+t/v)^(1/8:ℝ)-1))/(8*(v+t)) = 1/v*(1/8)*(1+t/v)^((1/8:ℝ)-1)
  rw [add_sub_cancel, Real.rpow_sub_one hp.ne']
  field_simp

theorem legendreD_jet (vp : 0 < v) (tp : 0 < t) :
    HasDerivAt (legendreD v) (-1 / stationaryRatio v t ^ 9) t := by
  have sp := stationaryRatio_pos vp tp
  have d := ((hasDerivAt_id' t).const_add v).fun_div ((stationaryRatio_jet vp tp).pow 8)
    (pow_ne_zero _ sp.ne')
  refine HasDerivAt.congr_of_eventuallyEq (f := fun u ↦ (v+u)/stationaryRatio v u ^ 8) ?_
    ((eventually_gt_nhds tp).mono fun _ hu ↦ legendreD_eq vp hu)
  convert d using 1
  change -1 / stationaryRatio v t ^ 9 =
    (1*stationaryRatio v t^8 - (v+t)*(8*stationaryRatio v t^7*
      ((1+stationaryRatio v t)/(8*(v+t)))))/(stationaryRatio v t^8)^2
  field_simp
  ring

theorem legendreD_second_jet (vp : 0 < v) (tp : 0 < t) :
    HasDerivAt (deriv (legendreD v))
      (9/(8*v*(1+stationaryRatio v t)^7*stationaryRatio v t^10)) t := by
  have sp := stationaryRatio_pos vp tp
  have d := (hasDerivAt_const t (-1:ℝ)).fun_div ((stationaryRatio_jet vp tp).pow 9)
    (pow_ne_zero _ sp.ne')
  refine HasDerivAt.congr_of_eventuallyEq (f := fun u ↦ -1 / stationaryRatio v u ^ 9) ?_
    ((eventually_gt_nhds tp).mono fun _ hu ↦ (legendreD_jet vp hu).deriv)
  convert d using 1
  change _ = (0*stationaryRatio v t^9 - (-1)*(9*stationaryRatio v t^8*
    ((1+stationaryRatio v t)/(8*(v+t)))))/(stationaryRatio v t^9)^2
  rw [← stationaryRatio_pow vp tp]
  field_simp
  ring

theorem legendreD_second_pos (vp : 0 < v) (tp : 0 < t) :
    0 < deriv (deriv (legendreD v)) t := by
  have sp := stationaryRatio_pos vp tp
  rw [(legendreD_second_jet vp tp).deriv]
  positivity

theorem stationaryPoint_deriv (T k n : ℝ) (vp : 0 < v) (tp : 0 < t) :
    stationaryPoint T k n v t = -shiftAmplitude T k n * deriv (legendreD v) t := by
  rw [(legendreD_jet vp tp).deriv]
  unfold stationaryPoint
  ring

section Stationary
variable (Tp : 0 < T) (kp : 0 < k) (np : 0 < n) (vp : 0 < v) (tp : 0 < t)
include Tp kp np vp tp

theorem stationaryPoint_pos : 0 < stationaryPoint T k n v t :=
  div_pos (by unfold shiftAmplitude; positivity) (pow_pos (stationaryRatio_pos vp tp) _)

/-- Invert the ninth-root ratio for any positive harmonic. -/
theorem stationaryRatio_iff {h : ℝ} (hp : 0 < h) :
    shiftRoot T k n / h^(1/9:ℝ) = stationaryRatio v t ↔ h = stationaryPoint T k n v t := by
  have sp := stationaryRatio_pos vp tp
  have ap : 0 < shiftAmplitude T k n := by unfold shiftAmplitude; positivity
  have root : (shiftRoot T k n)^9 = shiftAmplitude T k n := by
    unfold shiftRoot
    rw [← Real.rpow_mul_natCast ap.le]
    norm_num
  have ninth : (h^(1/9:ℝ))^9 = h := by
    rw [← Real.rpow_mul_natCast hp.le]
    norm_num
  have nn : 0 ≤ shiftRoot T k n / h^(1/9:ℝ) := by unfold shiftRoot; positivity
  rw [← pow_left_inj₀ nn sp.le (by decide : (9:ℕ) ≠ 0), div_pow, root, ninth,
    stationaryPoint, div_eq_iff hp.ne', eq_div_iff (pow_ne_zero _ sp.ne'), mul_comm h, eq_comm]

theorem stationaryPoint_ratio :
    shiftRoot T k n / (stationaryPoint T k n v t)^(1/9:ℝ) = stationaryRatio v t :=
  (stationaryRatio_iff Tp kp np vp tp (stationaryPoint_pos Tp kp np vp tp)).mpr rfl

/-- The stationary point is unique on the positive half-line. -/
theorem stationaryPoint_iff {h : ℝ} (hp : 0 < h) :
    v * harmonicSlope T k n h = t ↔ h = stationaryPoint T k n v t := by
  have nn : 0 ≤ 1+shiftRoot T k n / h^(1/9:ℝ) := by
    unfold shiftRoot shiftAmplitude
    positivity
  have sp := stationaryRatio_pos vp tp
  conv_rhs =>
    rw [← stationaryRatio_iff Tp kp np vp tp hp, ← add_right_inj (a := (1:ℝ)),
      ← pow_left_inj₀ nn (by positivity) (by decide : (8:ℕ) ≠ 0),
      ← mul_right_inj' vp.ne', stationaryRatio_pow vp tp]
  rw [harmonicSlope, mul_sub, mul_one]
  constructor <;> intro e <;> linarith only [e]

theorem stationaryPoint_slope :
    v * harmonicSlope T k n (stationaryPoint T k n v t) = t :=
  (stationaryPoint_iff Tp kp np vp tp (stationaryPoint_pos Tp kp np vp tp)).mpr rfl

/-- Stationary value of the original, unexpanded phase. -/
theorem stationaryPoint_phase :
    let h := stationaryPoint T k n v t
    v * predictedShift T k n h - t*h = shiftAmplitude T k n * legendreD v t := by
  intro h
  have hp : 0 < h := stationaryPoint_pos Tp kp np vp tp
  have sp := stationaryRatio_pos vp tp
  have root : h^(1/9:ℝ)+shiftRoot T k n = h^(1/9:ℝ)*(1+stationaryRatio v t) := by
    rw [← stationaryPoint_ratio Tp kp np vp tp]
    change _ = h^(1/9:ℝ)*(1+shiftRoot T k n/h^(1/9:ℝ))
    field_simp
  have ninth : (h^(1/9:ℝ))^9 = h := by
    rw [← Real.rpow_mul_natCast hp.le]
    norm_num
  have factor : v*(1+stationaryRatio v t)^9 = (v+t)*(1+stationaryRatio v t) := by
    rw [pow_succ, ← mul_assoc, stationaryRatio_pow vp tp]
  rw [predictedShift, root, mul_pow, ninth, mul_sub, mul_left_comm v h, factor,
    legendreD_eq vp tp]
  unfold h stationaryPoint
  field_simp
  ring

theorem stationaryPoint_curvature :
    (v * curvature T k n (stationaryPoint T k n v t))⁻¹ =
      shiftAmplitude T k n * deriv (deriv (legendreD v)) t := by
  have sp := stationaryRatio_pos vp tp
  have ap : 0 < shiftAmplitude T k n := by unfold shiftAmplitude; positivity
  rw [curvature, stationaryPoint_ratio Tp kp np vp tp, stationaryPoint,
    (legendreD_second_jet vp tp).deriv]
  field_simp

/-- The weight splits into a row factor and a frequency factor. -/
theorem stationaryPoint_weight :
    (√(v * curvature T k n (stationaryPoint T k n v t)))⁻¹ =
      √(shiftAmplitude T k n) * √(deriv (deriv (legendreD v)) t) := by
  rw [← Real.sqrt_inv, stationaryPoint_curvature Tp kp np vp tp,
    Real.sqrt_mul (by unfold shiftAmplitude; positivity)]

/-- All three identities of [C, (4.15)], with actual first and second
derivatives of both phases at the positive stationary point. -/
theorem stationary_legendre :
    let h := stationaryPoint T k n v t
    let A := shiftAmplitude T k n
    let f := predictedShift T k n
    0 < h ∧ v * deriv f h = t ∧ h = -A * deriv (legendreD v) t ∧
      v * f h - t*h = A * legendreD v t ∧
      (v * |deriv (deriv f) h|)^(-(1/2):ℝ) = √(A * deriv (deriv (legendreD v)) t) := by
  intro h A f
  have hp : 0 < h := stationaryPoint_pos Tp kp np vp tp
  have d := predicted_jets T k n hp
  have dd : HasDerivAt (deriv f) (-curvature T k n h) h :=
    d.2.congr_of_eventuallyEq ((eventually_gt_nhds hp).mono fun _ hu ↦
      (predicted_jets T k n hu).1.deriv)
  refine ⟨hp, ?_, stationaryPoint_deriv T k n vp tp,
    stationaryPoint_phase Tp kp np vp tp, ?_⟩
  · unfold f
    rw [d.1.deriv]
    exact stationaryPoint_slope Tp kp np vp tp
  · have cp : 0 < curvature T k n h := by
      unfold curvature shiftRoot shiftAmplitude
      positivity
    rw [dd.deriv, abs_neg, abs_of_pos cp, Real.rpow_neg (mul_pos vp cp).le,
      ← Real.sqrt_eq_rpow, ← Real.sqrt_inv]
    exact congrArg Real.sqrt (stationaryPoint_curvature Tp kp np vp tp)

/-- The half-open cutoff separates into the two index sets just as in [C, p. 14]. -/
theorem stationaryPoint_window (H : ℝ) :
    (H ≤ stationaryPoint T k n v t ∧ stationaryPoint T k n v t < 2*H) ↔
    (H / shiftAmplitude T k n ≤ -deriv (legendreD v) t ∧
      -deriv (legendreD v) t < 2*H / shiftAmplitude T k n) := by
  have ap : 0 < shiftAmplitude T k n := by unfold shiftAmplitude; positivity
  rw [div_le_iff₀ ap, lt_div_iff₀ ap, stationaryPoint_deriv T k n vp tp,
    mul_comm (-deriv (legendreD v) t), mul_neg, neg_mul]

end Stationary

variable {ρ U r V : ℝ} {H : ℕ}

/-- Coordinates for the two spacing counts following (4.15). -/
def legendreX (z K n k : ℝ) := (n/z)^2 * (k/K)^7

def legendreY (r V v t : ℝ) := r^8/V * legendreD v t

theorem legendreX_pos {z K : ℝ} (zp : 0 < z) (Kp : 0 < K) (np : 0 < n) (kp : 0 < k) :
    0 < legendreX z K n k := by
  unfold legendreX
  positivity

theorem legendreY_pos (rp : 0 < r) (Vp : 0 < V) (vp : 0 < v) (tp : 0 < t) :
    0 < legendreY r V v t :=
  mul_pos (by positivity) (legendreD_pos vp tp)

/-- Recover the difference of reciprocal eighth roots used for the second
spacing count in [C, p. 15]. -/
theorem legendreY_gap (rp : 0 < r) (Vp : 0 < V) (vp : 0 < v) (tp : 0 < t) :
    v^(-(1/8):ℝ) - (v+t)^(-(1/8):ℝ) =
      r * V^(-(1/8):ℝ) * (legendreY r V v t)^(-(1/8):ℝ) := by
  have gp : 0 < v^(-(1/8):ℝ) - (v+t)^(-(1/8):ℝ) :=
    sub_pos.mpr (Real.rpow_lt_rpow_of_neg vp (lt_add_of_pos_right _ tp) (by norm_num))
  rw [legendreY, Real.mul_rpow (by positivity) (legendreD_pos vp tp).le,
    Real.div_rpow (by positivity) Vp.le, ← Real.rpow_natCast_mul rp.le,
    legendreD, ← Real.rpow_intCast_mul gp.le, show (↑(8:ℕ):ℝ) * -(1/8) = -1 by norm_num,
    show (↑(-8:ℤ):ℝ) * -(1/8) = 1 by norm_num, Real.rpow_neg_one, Real.rpow_one]
  field_simp

/-- The precise normalization of the row amplitude, using ρ² = T H U. -/
theorem legendreX_amplitude (R : Rectangle T ρ U H) (rp : 0 < r) (k n : ℝ) :
    shiftAmplitude T k n = (16384/25:ℝ)*(H*r^9)*legendreX (Z ρ U r) (U*r) n k := by
  have Tp := R.t
  have up := R.u
  have ρp := R.rho
  unfold shiftAmplitude legendreX Z
  field_simp
  rw [R.identity]
  ring

/-- Exact product form for the double large sieve, with Y = H r V. -/
theorem legendre_normalization (R : Rectangle T ρ U H) (rp : 0 < r) (Vp : 0 < V)
    (k n v t : ℝ) :
    shiftAmplitude T k n * legendreD v t =
      (16384/25:ℝ)*(H*r*V)*legendreX (Z ρ U r) (U*r) n k*legendreY r V v t := by
  rw [legendreX_amplitude R rp, legendreY]
  field_simp

theorem stationaryPoint_phase_normalized (R : Rectangle T ρ U H)
    (rp : 0 < r) (Vp : 0 < V) (kp : 0 < k) (np : 0 < n) (vp : 0 < v) (tp : 0 < t) :
    let h := stationaryPoint T k n v t
    v * predictedShift T k n h - t*h =
      (16384/25:ℝ)*(H*r*V)*legendreX (Z ρ U r) (U*r) n k*legendreY r V v t :=
  (stationaryPoint_phase R.t kp np vp tp).trans (legendre_normalization R rp Vp k n v t)

end GaussCircle.Dual.Pair
