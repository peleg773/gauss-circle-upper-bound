module

public import GaussCircle.CubicSieveBox

/-! A discrete cubic sieve with arbitrary moment order q ≥ 2.
The positive density from the smoothing boxes has mass at most 3L
and squared integral at most L² R/v. This gives a factor R^(1/q). -/
set_option maxHeartbeats 900000
@[expose] public noncomputable section
namespace GaussCircle.Cubic.Smoothing
open MeasureTheory Set

private theorem young {u w q : ℝ} (hu : 0 ≤ u) (hw : 0 ≤ w) (hq : 2 ≤ q) :
    u*w ≤ u + u^2 + w^q := by
  rcases le_total w 1 with h | h
  · exact (mul_le_of_le_one_right hu h).trans
      ((le_add_of_nonneg_right (sq_nonneg _)).trans (le_add_of_nonneg_right (by positivity)))
  have h' : w^2 ≤ w^q := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le h hq
  nlinarith [sq_nonneg (u-w)]

private theorem scaled_young {g f q z L D M : ℝ} (hg : 0 ≤ g) (hf : 0 ≤ f)
    (hq : 2 ≤ q) (hz : 0 < z) (hl : 0 < L) (hd : 0 < D) (hm : 0 < M)
    (he : z^q = D*M/L^2) :
    g*f ≤ z*g + (z*L/D)*g^2 + (z*L/M)*f^q := by
  have h := young (show 0 ≤ g*L/D by positivity) (show 0 ≤ f/z by positivity) hq
  rw [Real.div_rpow hf hz.le, he] at h
  apply (mul_le_mul_iff_right₀ (show 0 < L/(z*D) by positivity)).mp
  convert h using 1 <;> field_simp

private theorem integrated {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {g f : α → ℝ} {q z L D M : ℝ}
    (hg : ∀ x, 0 ≤ g x) (hf : ∀ x, 0 ≤ f x)
    (ig : Integrable g μ) (ig₂ : Integrable (fun x => g x ^ 2) μ)
    (ifq : Integrable (fun x => f x ^ q) μ)
    (hg₁ : (∫ x, g x ∂μ) ≤ 3*L) (hg₂ : (∫ x, g x^2 ∂μ) ≤ D)
    (hfq : (∫ x, f x^q ∂μ) ≤ M)
    (hq : 2 ≤ q) (hz : 0 < z) (hl : 0 < L) (hd : 0 < D) (hm : 0 < M)
    (he : z^q = D*M/L^2) :
    (∫ x, g x*f x ∂μ) ≤ 5*z*L := by
  have i₁ := ig.const_mul z
  have i₂ := ig₂.const_mul (z*L/D)
  have i₃ := ifq.const_mul (z*L/M)
  refine (integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun x => mul_nonneg (hg x) (hf x))
    ((i₁.add i₂).add i₃) (Filter.Eventually.of_forall fun x =>
      scaled_young (hg x) (hf x) hq hz hl hd hm he)).trans ?_
  simp only [Pi.add_apply]
  have i₁₂ : Integrable (fun x => z*g x + (z*L/D)*g x^2) μ := i₁.add i₂
  rw [integral_add i₁₂ i₃, integral_add i₁ i₂, integral_const_mul,
    integral_const_mul, integral_const_mul]
  apply (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hg₁ hz.le)
    (mul_le_mul_of_nonneg_left hg₂ (by positivity : 0 ≤ z*L/D)))
    (mul_le_mul_of_nonneg_left hfq (by positivity : 0 ≤ z*L/M))).trans_eq
  field_simp
  ring

theorem continuous_moment {J : ℕ} (b : Fin J → ℂ) {q : ℝ} (hq : 0 < q) :
    Continuous (fun y => ‖weyl J b y‖ ^ q) :=
  (continuous_weyl J b).norm.rpow_const (fun _ => Or.inr hq.le)

/-- The ambient integral is unnormalized. N includes the size of the
ambient window relative to the smoothing volume and the factor J⁻ᑫ.
The relation P only has to contain pairs of overlapping boxes. -/
theorem discrete_rescaled {ι : Type*} [Fintype ι] {J : ℕ} {L R N q : ℝ}
    (hJ : 0 < J) (hl : 0 < L) (hr : 0 < R) (hn : 0 < N) (hq : 2 ≤ q)
    (x : ι → Point) (hL : (Fintype.card ι : ℝ) ≤ 3*L)
    {P : ι → ι → Prop} (hp : ∀ i j, (box J (x i) ∩ box J (x j)).Nonempty → P i j)
    (hR : (Sieve.pairCount P : ℝ) / L^2 ≤ R)
    {W : Set Point} (hw : IsCompact W) (incl : ∀ i, box J (x i) ⊆ W)
    {a : ι → ℂ} (ha : ∀ j, ‖a j‖ ≤ 1) {b : Fin J → ℂ}
    (moment : (∫ y in W, ‖weyl J (rescale J b) y‖ ^ q) ≤ boxVol J * N * (J : ℝ)^q) :
    ‖∑ j, a j * weyl J b (x j)‖ ≤ 10*J*L*(N*R)^(1/q) := by
  let v := boxVol J
  let μ := volume.restrict W
  let E := fun i => box J (x i)
  let f := fun y => ‖weyl J (rescale J b) y‖
  let z := (J:ℝ)*(N*R)^(1/q)
  have hq' : 0 < q := by linarith
  have hv : 0 < v := boxVol_pos hJ
  have hz : 0 < z := by unfold z; positivity
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hw.measure_ne_top
  have hE : ∀ i, MeasurableSet (E i) := fun _ => measurableSet_Icc
  have hV (i : ι) : μ.real (E i) = v := by
    rw [measureReal_restrict_apply (hE i), inter_eq_left.mpr (incl i)]
    exact volume_box hJ _
  have hf : Integrable f μ := (continuous_weyl _ _).norm.continuousOn.integrableOn_compact hw
  have ifq : Integrable (fun y => f y ^ q) μ :=
    (continuous_moment _ hq').continuousOn.integrableOn_compact hw
  have ig : Integrable (Sieve.density E v) μ := Sieve.density_integrable hE v
  have ig₂ : Integrable (fun y => Sieve.density E v y ^ 2) μ := by
    simp only [sq]
    exact Sieve.density_mul_integrable hE v ig
  have hd : (∫ y, Sieve.density E v y ^ 2 ∂μ) ≤ R*L^2/v :=
    (Sieve.density_sq hE hv hV hp).trans
      (div_le_div_of_nonneg_right ((div_le_iff₀ (by positivity)).mp hR) hv.le)
  have he : z^q = R*L^2/v*(v*N*(J:ℝ)^q)/L^2 := by
    rw [show z = (J:ℝ)*(N*R)^(1/q) from rfl, Real.mul_rpow (by positivity) (by positivity),
      one_div, Real.rpow_inv_rpow (by positivity) hq'.ne']
    field_simp
  have est := integrated (Sieve.density_nonneg E hv) (fun y => norm_nonneg _)
    ig ig₂ ifq ((Sieve.density_mass hE hv hV).trans_le hL) hd
    moment hq hz hl (by positivity) (by positivity) he
  rw [Sieve.integral_density_mul hE v hf] at est
  have heq (i : ι) : μ.restrict (E i) = volume.restrict (E i) :=
    Measure.restrict_restrict_of_subset (incl i)
  simp only [heq] at est
  refine (smooth_sum hJ x ha b).trans
    ((mul_le_mul_of_nonneg_left est (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_)
  unfold z
  ring

theorem discrete {ι : Type*} [Fintype ι] {J : ℕ} {L R N q : ℝ}
    (hJ : 0 < J) (hl : 0 < L) (hr : 0 < R) (hn : 0 < N) (hq : 2 ≤ q)
    (x : ι → Point) (hL : (Fintype.card ι : ℝ) ≤ 3*L)
    {P : ι → ι → Prop} (hp : ∀ i j, (box J (x i) ∩ box J (x j)).Nonempty → P i j)
    (hR : (Sieve.pairCount P : ℝ) / L^2 ≤ R)
    {W : Set Point} (hw : IsCompact W) (incl : ∀ i, box J (x i) ⊆ W)
    (moment : ∀ b : Fin J → ℂ, (∀ k, ‖b k‖ ≤ 1) →
      (∫ y in W, ‖weyl J b y‖ ^ q) ≤ boxVol J * N * (J : ℝ)^q)
    {a : ι → ℂ} (ha : ∀ j, ‖a j‖ ≤ 1) {b : Fin J → ℂ} (hb : ∀ k, ‖b k‖ ≤ 1) :
    ‖∑ j, a j * weyl J b (x j)‖ ≤ 10*J*L*(N*R)^(1/q) := by
  exact discrete_rescaled hJ hl hr hn hq x hL hp hR hw incl ha
    (moment _ (norm_rescale hJ hb))

end GaussCircle.Cubic.Smoothing
