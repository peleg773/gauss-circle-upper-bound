module

public import GaussCircle.Convolution
public import GaussCircle.Disk
public import Mathlib.MeasureTheory.Group.Integral

/-! Six-dimensional box smoothing for Lemma 6. The first four coordinates
are real representatives of torus points. We use a smaller fixed box than
in the draft, so the real part of every multiplier can be bounded below
without computing a product of sinc functions. -/
@[expose] public noncomputable section
open MeasureTheory Set
namespace GaussCircle.Sieve

abbrev Point := Fin 6 → ℝ

/-- The coordinate exponent is one-based. -/
def phase (k : ℕ) (y : Point) : ℝ := ∑ i, y i * (k : ℝ)^(i.val+1)
def wave (k : ℕ) (y : Point) : ℂ := e (phase k y)
def weyl (J : ℕ) (b : Fin J → ℂ) (y : Point) : ℂ :=
  ∑ k, b k * wave (k.val+1) y

theorem wave_add (k : ℕ) (x y : Point) : wave k (x + y) = wave k x * wave k y := by
  simp only [wave, phase, Pi.add_apply, add_mul, Finset.sum_add_distrib, e,
    Complex.ofReal_add, mul_add, Complex.exp_add]

theorem wave_exp (k : ℕ) (y : Point) :
    wave k y = Complex.exp (↑(2 * Real.pi * phase k y) * Complex.I) := by
  unfold wave e
  push_cast
  congr 1
  ring

theorem norm_wave (k : ℕ) (y : Point) : ‖wave k y‖ = 1 := by
  rw [wave_exp, Complex.norm_exp_ofReal_mul_I]

theorem continuous_wave (k : ℕ) : Continuous (wave k) := by
  unfold wave phase e
  fun_prop

theorem continuous_weyl (J : ℕ) (b : Fin J → ℂ) : Continuous (weyl J b) :=
  continuous_finsetSum _ fun _ _ => continuous_const.mul (continuous_wave _)

/-- Half-widths and volume. The product of the inverse powers is J⁻²¹. -/
def width (J : ℕ) (i : Fin 6) := 1 / (48 * (J : ℝ)^(i.val+1))
def box (J : ℕ) (x : Point) : Set Point := Icc (x - width J) (x + width J)
def boxVol (J : ℕ) : ℝ := 1 / (24^6 * (J : ℝ)^21)

variable {J : ℕ}

theorem width_pos (hJ : 0 < J) (i : Fin 6) : 0 < width J i := by
  unfold width
  positivity

theorem boxVol_pos (hJ : 0 < J) : 0 < boxVol J := by
  unfold boxVol
  positivity

theorem mem_box {x y : Point} :
    y ∈ box J x ↔ ∀ i, |y i - x i| ≤ width J i := by
  constructor
  · intro h i
    apply abs_le.mpr
    have h₁ : x i - width J i ≤ y i := h.1 i
    have h₂ : y i ≤ x i + width J i := h.2 i
    constructor <;> linarith
  · intro h
    constructor
    · intro i
      change x i - width J i ≤ y i
      linarith [(abs_le.mp (h i)).1]
    · intro i
      change y i ≤ x i + width J i
      linarith [(abs_le.mp (h i)).2]

theorem volume_box (hJ : 0 < J) (x : Point) : volume.real (box J x) = boxVol J := by
  have hl : x - width J ≤ x + width J := by
    intro i
    simp only [Pi.sub_apply, Pi.add_apply]
    linarith [width_pos hJ i]
  rw [box, measureReal_def, Real.volume_Icc_pi_toReal hl]
  simp only [Pi.add_apply, Pi.sub_apply, show ∀ a b : ℝ, a + b - (a - b) = 2*b from
    fun a b => by ring]
  norm_num [Fin.prod_univ_succ, width, boxVol]
  field_simp
  norm_num

/-- Closeness modulo one in coordinates 1–4, ordinary closeness in 5–6. -/
def near (J : ℕ) (x z : Point) : Prop :=
  ∀ i : Fin 6, ∃ n : ℤ, (4 ≤ i.val → n = 0) ∧
    |x i - z i - n| ≤ ((J : ℝ)^(i.val+1))⁻¹

theorem near_refl (J : ℕ) (x : Point) : near J x x := by
  intro i
  exact ⟨0, fun _ => rfl, by simp⟩

theorem near_of_overlap (hJ : 0 < J) {x z : Point}
    (h : (box J x ∩ box J z).Nonempty) : near J x z := by
  obtain ⟨y, hx, hz⟩ := h
  intro i
  refine ⟨0, fun _ => rfl, ?_⟩
  rw [Int.cast_zero, sub_zero]
  refine (abs_sub_le _ (y i) _).trans ?_
  rw [abs_sub_comm (x i)]
  refine (add_le_add ((mem_box.mp hx) i) ((mem_box.mp hz) i)).trans ?_
  unfold width
  field_simp
  norm_num

theorem phase_small (hJ : 0 < J) {k : ℕ} (hk : k ≤ J)
    {y : Point} (hy : y ∈ box J 0) : |phase k y| ≤ 1/6 := by
  have hk' : (k : ℝ) ≤ J := by exact_mod_cast hk
  unfold phase
  calc
    _ ≤ ∑ i, |y i * (k : ℝ)^(i.val+1)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin 6, (1/48 : ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      have hi : |y i| ≤ width J i := by simpa using mem_box.mp hy i
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (k : ℝ)^(i.val+1))]
      refine (mul_le_mul hi (pow_le_pow_left₀ (Nat.cast_nonneg k) hk' _)
        (by positivity) (width_pos hJ i).le).trans_eq ?_
      unfold width
      field_simp
    _ ≤ _ := by norm_num

theorem wave_re (hJ : 0 < J) {k : ℕ} (hk : k ≤ J)
    {y : Point} (hy : y ∈ box J 0) : 1/2 ≤ (wave k y).re := by
  rw [wave_exp, Complex.exp_ofReal_mul_I_re, ← Real.cos_abs, ← Real.cos_pi_div_three]
  refine Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) ?_
  rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
  nlinarith [phase_small hJ hk hy, Real.pi_pos]

/-- The unnormalized multiplier at a frequency on the moment curve. -/
def multiplier (J k : ℕ) : ℂ := ∫ y in box J 0, wave k y

theorem multiplier_lb (hJ : 0 < J) {k : ℕ} (hk : k ≤ J) :
    boxVol J / 2 ≤ ‖multiplier J k‖ := by
  have hi : IntegrableOn (wave k) (box J 0) :=
    (continuous_wave k).continuousOn.integrableOn_compact isCompact_Icc
  have hr : (∫ y in box J 0, (wave k y).re) = (multiplier J k).re := integral_re hi
  calc
    _ = ∫ _ : Point in box J 0, (1/2 : ℝ) := by
      rw [setIntegral_const, volume_box hJ, smul_eq_mul]
      ring
    _ ≤ ∫ y in box J 0, (wave k y).re :=
      setIntegral_mono_on (integrableOn_const isCompact_Icc.measure_ne_top)
        hi.re measurableSet_Icc (fun _ hy => wave_re hJ hk hy)
    _ ≤ _ := hr.trans_le (Complex.re_le_norm _)

theorem shifted_wave_integral (J k : ℕ) (x : Point) :
    (∫ y in box J x, wave k y) = wave k x * multiplier J k := by
  have hm (z : Point) : MeasurableSet (box J z) := measurableSet_Icc
  have hshift (y : Point) : x + y ∈ box J x ↔ y ∈ box J 0 := by
    simp [mem_box]
  rw [← integral_indicator (hm x), ← integral_add_left_eq_self _ x,
    multiplier, ← integral_const_mul, ← integral_indicator (hm 0)]
  apply integral_congr_ae
  filter_upwards with y
  by_cases hy : y ∈ box J 0
  · rw [indicator_of_mem ((hshift y).mpr hy), indicator_of_mem hy, wave_add]
  · rw [indicator_of_notMem (mt (hshift y).mp hy), indicator_of_notMem hy]

/-- Divide each original coefficient by its own multiplier, scaling
the whole sum so the new coefficients remain in the unit disk. -/
def rescale (J : ℕ) (b : Fin J → ℂ) (k : Fin J) : ℂ :=
  (↑(boxVol J / 2) * b k) / multiplier J (k.val+1)

theorem norm_rescale (hJ : 0 < J) {b : Fin J → ℂ} (hb : ∀ k, ‖b k‖ ≤ 1)
    (k : Fin J) : ‖rescale J b k‖ ≤ 1 := by
  have hv : 0 < boxVol J / 2 := half_pos (boxVol_pos hJ)
  have hm := multiplier_lb hJ k.isLt
  rw [rescale, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hv]
  exact (div_le_one (hv.trans_le hm)).mpr ((mul_le_of_le_one_right hv.le (hb k)).trans hm)

theorem integral_rescale (hJ : 0 < J) (b : Fin J → ℂ) (x : Point) :
    (∫ y in box J x, weyl J (rescale J b) y) = ↑(boxVol J / 2) * weyl J b x := by
  have hi (k : Fin J) : IntegrableOn (wave (k.val+1)) (box J x) :=
    (continuous_wave _).continuousOn.integrableOn_compact isCompact_Icc
  unfold weyl
  rw [integral_finsetSum _ (fun k _ => (hi k).const_mul _), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  have hm := norm_pos_iff.mp ((half_pos (boxVol_pos hJ)).trans_le
    (multiplier_lb hJ k.isLt))
  rw [integral_const_mul, shifted_wave_integral, rescale]
  field_simp

theorem smoothed_weyl_le (hJ : 0 < J) (b : Fin J → ℂ) (x : Point) :
    ‖weyl J b x‖ ≤ 2 * ((boxVol J)⁻¹ * ∫ y in box J x, ‖weyl J (rescale J b) y‖) := by
  have hv := boxVol_pos hJ
  have h := norm_integral_le_integral_norm (μ := volume.restrict (box J x))
    (weyl J (rescale J b))
  rw [integral_rescale hJ, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (half_pos hv)] at h
  field_simp
  linarith

/-- The weighted discrete sum is dominated by the integral against
twice the positive box density. No separation of the points is assumed. -/
theorem smooth_sum {ι : Type*} [Fintype ι] (hJ : 0 < J) (x : ι → Point)
    {a : ι → ℂ} (ha : ∀ j, ‖a j‖ ≤ 1) (b : Fin J → ℂ) :
    ‖∑ j, a j * weyl J b (x j)‖ ≤
      2 * ∑ j, (boxVol J)⁻¹ * ∫ y in box J (x j), ‖weyl J (rescale J b) y‖ := by
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (ha j)).trans (smoothed_weyl_le hJ b _)

end GaussCircle.Sieve
