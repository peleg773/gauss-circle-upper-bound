module

public import GaussCircle.Phases
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Topology.Order.IntermediateValue

/-! The positive saddle of the third transformation in Lemma 7. The small
parameter is a = ωd²/u with d = h/ℓ - v. We use the branch through z = 1. -/
@[expose] public noncomputable section
namespace GaussCircle.Arc

open Real

/-- There is exactly one solution on the branch near 1. -/
theorem existsUnique_saddleRoot {a : ℝ} (ha : |a| ≤ 1/8) :
    ∃! z : ℝ, z ∈ Set.Icc (7/8) (9/8) ∧ z^3 - z^2 = -a/2 := by
  have hc : Continuous (fun z : ℝ => z^3 - z^2) :=
    (continuous_pow 3).sub (continuous_pow 2)
  have hm : -a/2 ∈ Set.Icc ((7/8)^3 - (7/8)^2) ((9/8)^3 - (9/8)^2) := by
    obtain ⟨hl, hr⟩ := abs_le.mp ha
    constructor <;> linarith
  obtain ⟨z, hz, he⟩ := intermediate_value_Icc (by norm_num : (7:ℝ)/8 ≤ 9/8)
    hc.continuousOn hm
  refine ⟨z, ⟨hz, he⟩, ?_⟩
  rintro w ⟨hw, hw'⟩
  have hzw := mul_le_mul hz.1 hw.1 (by norm_num) (by linarith [hz.1])
  have hp : 0 < w^2 + w*z + z^2 - w - z := by
    linarith only [hzw, sq_nonneg (w-1/2), sq_nonneg (z-1/2)]
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp _).resolve_right hp.ne'
  change z^3 - z^2 = -a/2 at he
  linarith only [hw', he]

/-- In particular, at a = 0 the branch passes through z = 1. -/
theorem saddleRoot_bound {a z : ℝ} (hz : 7/8 ≤ z) (he : z^3 - z^2 = -a/2) :
    |z-1| ≤ |a| := by
  have hl : 1 ≤ 2*z^2 := by nlinarith
  have ha : a = (1-z)*(2*z^2) := by linarith only [he]
  rw [ha, abs_mul, abs_sub_comm 1 z, abs_of_nonneg (zero_le_one.trans hl)]
  exact le_mul_of_one_le_right (abs_nonneg _) hl

/-- The reference point used for the interval cuts. -/
def kZero (u d : ℝ) := u/d^2

/-- The actual stationary point in the original k coordinate. -/
def kStar (u d z : ℝ) := kZero u d * z^2

variable {u d ω z : ℝ}

/-- Moving the saddle back to the reference point costs at most 4|ω|. -/
theorem saddle_displacement (hu : 0 < u) (hd : 0 < d) (hz : z ∈ Set.Icc (7/8) (9/8))
    (he : z^3 - z^2 = -(ω*d^2/u)/2) :
    |kStar u d z - kZero u d| ≤ 4 * |ω| := by
  have hk : 0 < kZero u d := by unfold kZero; positivity
  have hscale : kZero u d * |ω*d^2/u| = |ω| := by
    unfold kZero
    rw [abs_div, abs_mul, abs_of_pos hu, abs_of_nonneg (sq_nonneg d)]
    field_simp
  rw [show kStar u d z - kZero u d = kZero u d * (z-1) * (z+1) by unfold kStar; ring,
    abs_mul, abs_mul, abs_of_pos hk, abs_of_pos (show 0 < z+1 by linarith [hz.1])]
  calc
    _ ≤ kZero u d * |ω*d^2/u| * 4 :=
      mul_le_mul (mul_le_mul_of_nonneg_left (saddleRoot_bound hz.1 he) hk.le)
        (by linarith [hz.2]) (by linarith [hz.1]) (by positivity)
    _ = _ := by rw [hscale, mul_comm]

theorem sqrt_kStar (hu : 0 < u) (hd : 0 < d) (hz : 0 < z) :
    √(kStar u d z) = √u / d * z := by
  unfold kStar kZero
  rw [sqrt_mul (by positivity), sqrt_div hu.le, sqrt_sq hd.le, sqrt_sq hz.le]

/-- The phase after subtracting the dual frequency, with d = h/ℓ - v. -/
def thirdPhase (ℓ α u d ω k : ℝ) := ℓ * (α + 2*√u*√k + ω*√u/√k - d*k)

theorem thirdPhase_derivative (ℓ α u d ω : ℝ) {k : ℝ} (hk : 0 < k) :
    HasDerivAt (thirdPhase ℓ α u d ω)
      (ℓ * (√u/√k - ω*√u/(2*(√k)^3) - d)) k := by
  have hs := Real.hasDerivAt_sqrt hk.ne'
  have h := ((((hs.const_mul (2*√u)).const_add α).add
    ((hasDerivAt_const k (ω*√u)).div hs (sqrt_pos.mpr hk).ne')).sub
    ((hasDerivAt_id' k).const_mul d)).const_mul ℓ
  convert h using 1
  · rfl
  field_simp
  ring

/-- The cubic makes the derivative in k vanish, including the perturbation. -/
theorem thirdPhase_stationary (ℓ α : ℝ) (hu : 0 < u) (hd : 0 < d) (hz : 0 < z)
    (he : z^3 - z^2 = -(ω*d^2/u)/2) :
    HasDerivAt (thirdPhase ℓ α u d ω) 0 (kStar u d z) := by
  have hk : 0 < kStar u d z := by unfold kStar kZero; positivity
  have hs : 0 < √u := sqrt_pos.mpr hu
  have ht : ω*√u/(2*(√u/d*z)^3) = (ω*d^2/u/2)*d/z^3 := by
    conv_rhs => rw [← sq_sqrt hu.le]
    field_simp
  convert thirdPhase_derivative ℓ α u d ω hk using 1
  rw [sqrt_kStar hu hd hz, ht, show ω*d^2/u/2 = -(z^3-z^2) by linarith only [he]]
  field_simp
  ring

/-- Exact stationary value with the quadratic remainder of Lemma 7. -/
theorem thirdPhase_value (ℓ α : ℝ) (hu : 0 < u) (hd : 0 < d) (hz : 0 < z)
    (he : z^3 - z^2 = -(ω*d^2/u)/2) :
    thirdPhase ℓ α u d ω (kStar u d z) =
      ℓ*α + ℓ*u/d + ℓ*ω*d + ℓ*ω^2*d^3/u * ((2*z-1)/(4*z^4)) := by
  have hs : 0 < √u := sqrt_pos.mpr hu
  calc
    _ = ℓ*α + ℓ*u/d * (2*z - z^2 + (ω*d^2/u)/z) := by
      unfold thirdPhase
      rw [sqrt_kStar hu hd hz, show 2*√u*(√u/d*z) = 2*u/d*z by
        rw [show 2*√u*(√u/d*z) = 2*(√u)^2/d*z by ring, sq_sqrt hu.le]]
      unfold kStar kZero
      field_simp
      ring
    _ = _ := by rw [saddle_scaled ℓ u d ω z hu.ne' hd.ne' hz.ne' he]; ring

/-- A uniform bound on the remainder, valid for either sign of ℓ. -/
theorem thirdPhase_error (ℓ α : ℝ) (hu : 0 < u) (hd : 0 < d)
    (hz : z ∈ Set.Icc (7/8) (9/8)) (he : z^3 - z^2 = -(ω*d^2/u)/2) :
    |thirdPhase ℓ α u d ω (kStar u d z) - (ℓ*α + ℓ*u/d + ℓ*ω*d)| ≤
      |ℓ| * ω^2*d^3/u := by
  have hp : 0 < z := by linarith [hz.1]
  have hb : |(2*z-1)/(4*z^4)| ≤ 1 := by
    rw [abs_div, abs_of_pos (show 0 < 4*z^4 by positivity),
      div_le_iff₀ (by positivity), abs_le]
    have hl := pow_le_pow_left₀ (by norm_num) hz.1 4
    constructor <;> linarith only [hl, hz.1, hz.2]
  rw [thirdPhase_value ℓ α hu hd hp he, add_sub_cancel_left, abs_mul, abs_div,
    abs_mul, abs_mul, abs_of_pos hu, abs_of_pos (pow_pos hd 3), abs_of_nonneg (sq_nonneg ω)]
  exact mul_le_of_le_one_right (by positivity) hb

/-- The main term as written in the dual frequency h of Lemma 7. -/
theorem thirdPhase_dual (α h v : ℝ) {ℓ : ℝ} (hℓ : ℓ ≠ 0)
    (hu : 0 < u) (hd : 0 < d) (hdv : d = h/ℓ - v) (hz : 0 < z)
    (he : z^3 - z^2 = -(ω*d^2/u)/2) :
    thirdPhase ℓ α u d ω (kStar u d z) =
      ℓ*(α - ω*v) + h*ω + ℓ*u/d + ℓ*ω^2*d^3/u * ((2*z-1)/(4*z^4)) := by
  have hh : h = ℓ*(d+v) := by rw [hdv, sub_add_cancel]; field_simp
  rw [thirdPhase_value ℓ α hu hd hz he, hh]
  ring

/-- The change of variable in the second interval cut on the positive branch. -/
theorem kZero_cut {ℓ : ℝ} (h v : ℝ) (hℓ : 0 < ℓ)
    (hu : 0 < u) (hd : 0 < d) (hdv : d = h/ℓ - v) :
    ℓ / √(kZero u d) = |h - v*ℓ| / √u := by
  have hh : h - v*ℓ = ℓ*d := by rw [hdv]; field_simp
  rw [hh, abs_of_pos (mul_pos hℓ hd), kZero, sqrt_div hu.le, sqrt_sq hd.le, div_div_eq_mul_div]

/-- All the saddle conclusions under the single smallness assumption on a. -/
theorem thirdPhase_saddle (ℓ α : ℝ) (hu : 0 < u) (hd : 0 < d) (ha : |ω*d^2/u| ≤ 1/8) :
    ∃! z : ℝ, z ∈ Set.Icc (7/8) (9/8) ∧ z^3 - z^2 = -(ω*d^2/u)/2 ∧
      |kStar u d z - kZero u d| ≤ 4 * |ω| ∧
      HasDerivAt (thirdPhase ℓ α u d ω) 0 (kStar u d z) ∧
      |thirdPhase ℓ α u d ω (kStar u d z) - (ℓ*α + ℓ*u/d + ℓ*ω*d)| ≤
        |ℓ| * ω^2*d^3/u := by
  obtain ⟨z, ⟨hz, he⟩, huniq⟩ := existsUnique_saddleRoot ha
  have hp : 0 < z := by linarith [hz.1]
  exact ⟨z, ⟨hz, he, saddle_displacement hu hd hz he,
    thirdPhase_stationary ℓ α hu hd hp he, thirdPhase_error ℓ α hu hd hz he⟩,
    fun w hw => huniq w ⟨hw.1, hw.2.1⟩⟩

end GaussCircle.Arc
