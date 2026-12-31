module

public import GaussCircle.ArcQuadratic

/-! Joint regularity and uniform bounds for the quadratic saddle coefficients. -/

public section
namespace GaussCircle.Arc.Quadratic
open Real Set

private theorem regular {s x : ℝ} (hs : |s| ≤ 1/16) (hx : 1/2 ≤ x) :
    ContDiffAt ℝ 1 (fun p : ℝ × ℝ => c p.1 p.2) (s, x) ∧
    ContinuousAt (fun p : ℝ × ℝ => jac p.1 p.2) (s, x) ∧
    ContinuousAt (fun p : ℝ × ℝ => M p.1) (s, x) := by
  obtain ⟨xp, sp, rp, wp⟩ := positive hs hx
  have h₁ : ContDiffAt ℝ 1 (fun _ : ℝ × ℝ => (1 : ℝ)) (s, x) := contDiffAt_const
  have h₂ : ContDiffAt ℝ 1 (fun _ : ℝ × ℝ => (2 : ℝ)) (s, x) := contDiffAt_const
  have ha : ContDiffAt ℝ 1 (fun p : ℝ × ℝ => √(1-p.1)) (s, x) :=
    (h₁.sub contDiffAt_fst).sqrt sp.ne'
  have hr : ContDiffAt ℝ 1 (fun p : ℝ × ℝ => root p.1 p.2) (s, x) :=
    (h₁.sub (contDiffAt_fst.div contDiffAt_snd xp.ne')).sqrt rp.ne'
  have hd := h₂.mul (contDiffAt_snd.pow 2)
  have dp : 0 < 2*x^2 := by positivity
  have hw : ContDiffAt ℝ 1 (fun p : ℝ × ℝ => weight p.1 p.2) (s, x) :=
    h₁.sub ((contDiffAt_fst.mul (contDiffAt_snd.add h₁)).div hd dp.ne')
  have ap := Real.sqrt_pos.2 sp
  have rp' : 0 < root s x := Real.sqrt_pos.2 rp
  refine ⟨?_, hw.continuousAt.div hr.continuousAt rp'.ne', h₂.continuousAt.div ha.continuousAt ap.ne'⟩
  exact (h₂.div ((ha.mul hw).mul hr) (mul_pos (mul_pos ap wp) rp').ne').mul
    (((ha.mul hr).add ((ha.mul contDiffAt_fst).div (contDiffAt_snd.mul (hr.add ha))
      (mul_pos xp (add_pos rp' ap)).ne')).sub
        ((contDiffAt_fst.mul ((h₂.mul contDiffAt_snd).add h₁)).div hd dp.ne'))

/-- Continuity of the derivative in the second coordinate, jointly in both variables. -/
private theorem partial_cont {s x : ℝ} (hs : |s| ≤ 1/16) (hx : 1/2 ≤ x) :
    ContinuousAt (fun p : ℝ × ℝ => deriv (c p.1) p.2) (s, x) := by
  have hi : ContDiffAt ℝ 1 (fun q : (ℝ × ℝ) × ℝ => (q.1.1, q.2)) ((s, x), x) := by
    fun_prop
  have h : ContDiffAt ℝ 1 (fun q : (ℝ × ℝ) × ℝ => c q.1.1 q.2) ((s, x), x) :=
    (regular hs hx).1.comp ((s, x), x) (f := fun q => (q.1.1, q.2)) hi
  have hf : ContDiffAt ℝ 0 (fun p : ℝ × ℝ => fderiv ℝ (c p.1) p.2) (s, x) :=
    ContDiffAt.fderiv (f := fun p : ℝ × ℝ => c p.1) (g := Prod.snd) h contDiffAt_snd le_rfl
  exact hf.continuousAt.clm_apply (continuousAt_const (y := (1 : ℝ)))

theorem c_jet {s x : ℝ} (hs : |s| ≤ 1/16) (hx : 1/2 ≤ x) :
    HasDerivAt (c s) (deriv (c s) x) x ∧ ContinuousAt (deriv (c s)) x ∧ ContinuousAt (jac s) x := by
  obtain ⟨hc, hj, _⟩ := regular hs hx
  have hi : DifferentiableAt ℝ (fun t : ℝ => (s, t)) x := by fun_prop
  have hd : DifferentiableAt ℝ (c s) x := hc.differentiableAt_one.comp x hi
  exact ⟨hd.hasDerivAt, (partial_cont hs hx).comp hi.continuousAt, hj.comp hi.continuousAt⟩

theorem uniform : ∃ B : ℝ, 1 ≤ B ∧ ∀ s : ℝ, |s| ≤ 1/16 → M s ≤ B ∧
    ∀ x ∈ Icc (1/2 : ℝ) 2, |c s x| ≤ B ∧ |deriv (c s) x| ≤ B ∧ jac s x ≤ B := by
  let K := Icc (-(1/16) : ℝ) (1/16) ×ˢ Icc (1/2 : ℝ) 2
  let F := fun p : ℝ × ℝ => max (M p.1)
    (max |c p.1 p.2| (max |deriv (c p.1) p.2| (jac p.1 p.2)))
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hF : ContinuousOn F K := by
    rintro ⟨s, x⟩ ⟨hs, hx, _⟩
    have hs' : |s| ≤ 1/16 := abs_le.mpr hs
    obtain ⟨hc, hj, hM⟩ := regular hs' hx
    apply ContinuousAt.continuousWithinAt
    exact hM.max (hc.continuousAt.abs.max ((partial_cont hs' hx).abs.max hj))
  obtain ⟨B, hB⟩ := hK.bddAbove_image hF
  refine ⟨max 1 B, le_max_left _ _, fun s hs => ?_⟩
  have h (x : ℝ) (hx : x ∈ Icc (1/2 : ℝ) 2) : M s ≤ max 1 B ∧
      |c s x| ≤ max 1 B ∧ |deriv (c s) x| ≤ max 1 B ∧ jac s x ≤ max 1 B := by
    have hb : F (s, x) ≤ B := hB (mem_image_of_mem F (show (s, x) ∈ K from ⟨abs_le.mp hs, hx⟩))
    simpa only [F, max_le_iff] using hb.trans (le_max_right 1 B)
  exact ⟨(h 1 (by norm_num)).1, fun x hx => (h x hx).2⟩

end GaussCircle.Arc.Quadratic
