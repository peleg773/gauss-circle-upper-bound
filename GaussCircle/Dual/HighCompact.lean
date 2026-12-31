module

public import GaussCircle.Dual.HighShape

/-! Joint regularity of the saddle coefficients up to the limiting parameter s = 0. -/

set_option maxHeartbeats 4800000
set_option maxRecDepth 4000

public section
namespace GaussCircle.Dual.Pair.High.Shape
open Real Set

private theorem shape_smooth :
    ContDiff ℝ 1 (fun p : ℝ × ℝ => shape p.1 p.2) := by
  unfold shape
  fun_prop

private theorem weight_smooth :
    ContDiff ℝ 1 (fun p : ℝ × ℝ => weight p.1 p.2) := by
  unfold weight
  fun_prop

private theorem shapeGap_smooth :
    ContDiff ℝ 1 (fun p : ℝ × ℝ => shapeGap p.1 p.2) := by
  unfold shapeGap
  fun_prop

private theorem weightGap_smooth :
    ContDiff ℝ 1 (fun p : ℝ × ℝ => weightGap p.1 p.2) := by
  unfold weightGap
  fun_prop

private theorem root_one_smooth {s z : ℝ} (hs : 0 ≤ s) :
    ContDiffAt ℝ 1 (fun p : ℝ × ℝ => √(shape p.1 1)) (s, z) := by
  have h : ContDiffAt ℝ 1 (fun p : ℝ × ℝ => shape p.1 1) (s, z) :=
    shape_smooth.comp₂_contDiffAt contDiffAt_fst (contDiffAt_const (c := 1))
  exact h.sqrt (shape_pos hs zero_lt_one).ne'

private theorem c_smooth {s z : ℝ} (hs : 0 ≤ s) (hz : 0 < z) :
    ContDiffAt ℝ 1 (fun p : ℝ × ℝ => c p.1 p.2) (s, z) := by
  have hr : ContDiffAt ℝ 1 (fun p : ℝ × ℝ => √(shape p.1 p.2)) (s, z) :=
    shape_smooth.contDiffAt.sqrt (shape_pos hs hz).ne'
  have hr₁ := root_one_smooth (z := z) hs
  have hpos := Real.sqrt_pos.2 (shape_pos hs hz)
  have hpos₁ := Real.sqrt_pos.2 (shape_pos hs zero_lt_one)
  have h9 : ContDiffAt ℝ 1 (fun _ : ℝ × ℝ => (9 : ℝ)) (s, z) := contDiffAt_const
  exact (h9.div (weight_smooth.contDiffAt.mul hr) (mul_pos (weight_pos hs hz) hpos).ne').mul
    ((((contDiffAt_snd.pow 8).mul shapeGap_smooth.contDiffAt).div
      (hr.add hr₁) (add_pos hpos hpos₁).ne').add
      (weightGap_smooth.contDiffAt.div hr₁ hpos₁.ne'))

private theorem d_cont {s z : ℝ} (hs : 0 ≤ s) (hz : 0 < z) :
    ContinuousAt (fun p : ℝ × ℝ => d p.1 p.2) (s, z) :=
  weight_smooth.continuous.continuousAt.div shape_smooth.continuous.continuousAt.sqrt
    (Real.sqrt_pos.2 (shape_pos hs hz)).ne'

/-- Differentiate the family along the second coordinate while retaining both parameters. -/
private theorem partial_cont {s z : ℝ} (hs : 0 ≤ s) (hz : 0 < z) :
    ContinuousAt (fun p : ℝ × ℝ => deriv (c p.1) p.2) (s, z) := by
  have hi : ContDiffAt ℝ 1 (fun q : (ℝ × ℝ) × ℝ => (q.1.1, q.2)) ((s, z), z) := by
    fun_prop
  have h : ContDiffAt ℝ 1 (fun q : (ℝ × ℝ) × ℝ => c q.1.1 q.2) ((s, z), z) :=
    (c_smooth hs hz).comp ((s, z), z) (f := fun q => (q.1.1, q.2)) hi
  have hf : ContDiffAt ℝ 0 (fun p : ℝ × ℝ => fderiv ℝ (c p.1) p.2) (s, z) :=
    ContDiffAt.fderiv (f := fun p : ℝ × ℝ => c p.1) (g := Prod.snd) h contDiffAt_snd le_rfl
  exact hf.continuousAt.clm_apply (continuousAt_const (y := (1 : ℝ)))

theorem c_jet {s z : ℝ} (hs : 0 < s) (hz : 0 < z) :
    HasDerivAt (c s) (deriv (c s) z) z ∧ ContinuousAt (deriv (c s)) z ∧ ContinuousAt (d s) z := by
  have hi : DifferentiableAt ℝ (fun t : ℝ => (s, t)) z := by fun_prop
  have hc : DifferentiableAt ℝ (c s) z := (c_smooth hs.le hz).differentiableAt_one.comp z hi
  exact ⟨hc.hasDerivAt, (partial_cont hs.le hz).comp hi.continuousAt,
    (d_cont hs.le hz).comp hi.continuousAt⟩

theorem uniform : ∃ B : ℝ, 1 ≤ B ∧ ∀ s : ℝ, 0 < s → s ≤ 1 → M s ≤ B ∧
    ∀ z ∈ Icc (1/2 : ℝ) 2, |c s z| ≤ B ∧ |deriv (c s) z| ≤ B ∧ d s z ≤ B := by
  let K := Icc (0 : ℝ) 1 ×ˢ Icc (1/2 : ℝ) 2
  let F := fun p : ℝ × ℝ => max (M p.1)
    (max |c p.1 p.2| (max |deriv (c p.1) p.2| (d p.1 p.2)))
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hF : ContinuousOn F K := by
    rintro ⟨s, z⟩ ⟨⟨hs, _⟩, hz, _⟩
    have hz' : 0 < z := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1/2) hz
    have hM : ContinuousAt (fun p : ℝ × ℝ => M p.1) (s, z) :=
      continuousAt_const.div (root_one_smooth hs).continuousAt
        (Real.sqrt_pos.2 (shape_pos hs zero_lt_one)).ne'
    apply ContinuousAt.continuousWithinAt
    exact hM.max ((c_smooth hs hz').continuousAt.abs.max
      ((partial_cont hs hz').abs.max (d_cont hs hz')))
  obtain ⟨B, hB⟩ := hK.bddAbove_image hF
  refine ⟨max 1 B, le_max_left _ _, fun s hs hs₁ => ?_⟩
  have h (z : ℝ) (hz : z ∈ Icc (1/2 : ℝ) 2) : M s ≤ max 1 B ∧
      |c s z| ≤ max 1 B ∧ |deriv (c s) z| ≤ max 1 B ∧ d s z ≤ max 1 B := by
    have hb : F (s, z) ≤ B := hB (mem_image_of_mem F (show (s, z) ∈ K from ⟨⟨hs.le, hs₁⟩, hz⟩))
    simpa only [F, max_le_iff] using hb.trans (le_max_right 1 B)
  exact ⟨(h 1 (by norm_num)).1, fun z hz => (h z hz).2⟩

end GaussCircle.Dual.Pair.High.Shape
