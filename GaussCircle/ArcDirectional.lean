module

public import GaussCircle.ArcCutMoment
public import GaussCircle.ArcDirections

/-! The use of [D, (1.7)] on page 24. The analytic assumption is
its periodic half-plane form at p = 10, including the transference
to finite Fourier sums. The lines never hit a frequency. -/
set_option maxHeartbeats 1200000
@[expose] public noncomputable section
namespace GaussCircle.Arc.Horizontal
open Finset

def whole (S : Finset Site) (c : Site → ℂ) :=
  mean fun p => ‖poly S c p.1 p.2‖^10

theorem whole_nonneg (S : Finset Site) (c : Site → ℂ) : 0 ≤ whole S c := by
  unfold whole mean
  exact MeasureTheory.integral_nonneg fun _ =>
    MeasureTheory.integral_nonneg fun _ => by positivity

def Directional (C : ℝ) : Prop :=
  ∀ S : Finset Site, ∀ (D : Finset ℝ) (hD : D.Nonempty),
    (∀ r ∈ D, ∀ p ∈ S, (p.1:ℝ)-r*p.2 ≠ 0) →
    ∀ c : Site → ℂ,
      mean (fun p => (D.sup' hD fun r => ‖poly (half S r) c p.1 p.2‖)^10) ≤
        (C*(1+Real.log ((D.card:ℝ)+2)))^10 * whole S c

theorem logCost_nonneg (L : ℕ) : 0 ≤ logCost L := by
  have a := Real.log_nonneg (show 1 ≤ 2*(L:ℝ)+2 by linarith [Nat.cast_nonneg (α:=ℝ) L])
  have b := Real.log_nonneg (show 1 ≤ 2*((8*L^2:ℕ):ℝ)+2 by
    linarith [Nat.cast_nonneg (α:=ℝ) (8*L^2)])
  unfold logCost
  positivity

theorem directional_moment {C : ℝ} (cp : 0 < C) (dir : Directional C)
    (S : Finset Site) (pos : ∀ p ∈ S, 0 < p.2) (c : Site → ℂ) :
    (angles S).moment c ≤ (2*C*(1+Real.log ((S.card:ℝ)+3)))^10 * whole S c := by
  obtain ⟨D,hD,sz,avoid,split⟩ := directions S pos
  let M (p : ℝ × ℝ) := D.sup' hD fun r => ‖poly (half S r) c p.1 p.2‖
  have cm : Continuous M := by
    refine Continuous.finset_sup'_apply (f := fun r (p : ℝ × ℝ) =>
      ‖poly (half S r) c p.1 p.2‖) hD ?_
    intro r _
    unfold poly term CommonPrime.osc
    fun_prop
  have hm (p : ℝ × ℝ) : (angles S).maximal c p.1 p.2 ^ 10 ≤ 2^10 * M p ^ 10 := by
    obtain ⟨A,hA,e⟩ := (angles S).attained c p.1 p.2
    obtain ⟨K,rfl⟩ := mem_family.mp hA
    rw [e,← mul_pow]
    exact pow_le_pow_left₀ (_root_.norm_nonneg _) (angular_le hD split K c _ _) _
  have hs := mean_mono (((angles S).cont c).pow 10) (continuous_const.mul (cm.pow 10)) hm
  change (angles S).moment c ≤ mean (fun p => 2^10*M p^10) at hs
  rw [mean_mul] at hs
  apply hs.trans
  apply (mul_le_mul_of_nonneg_left (dir S D hD avoid c) (by norm_num : (0:ℝ) ≤ 2^10)).trans
  have lg : Real.log ((D.card:ℝ)+2) ≤ Real.log ((S.card:ℝ)+3) :=
    Real.log_le_log (by positivity) (by
      have := Nat.cast_le (α:=ℝ) |>.mpr sz
      push_cast at this
      linarith)
  have lp := Real.log_nonneg (show 1 ≤ (D.card:ℝ)+2 by
    linarith [Nat.cast_nonneg (α:=ℝ) D.card])
  rw [← mul_assoc,← mul_pow,← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) _)
    (whole_nonneg ..)

def cutLoss (C : ℝ) (L n : ℕ) := 2*C*(logCost L*(1+Real.log ((n:ℝ)+3)))

theorem all_cuts {C : ℝ} (cp : 0 < C) (dir : Directional C)
    {L : ℕ} (hl : 1 ≤ L) {v : ℝ} (hv : 0 ≤ v) (hu : v ≤ 1)
    {S : Finset Site} (bd : bounded S L) (pos : ∀ p ∈ S, 0 < p.2) (c : Site → ℂ) :
    mean (fun p => ((cuts S v).maximal c (p.1-p.2*v) p.2)^10) ≤
      (cutLoss C L S.card)^10 * whole S c := by
  apply (cut_moment hl hv hu bd c).trans
  refine (mul_le_mul_of_nonneg_left (directional_moment cp dir S pos c)
    (by positivity : 0 ≤ (logCost L)^10)).trans_eq ?_
  rw [← mul_assoc,← mul_pow]
  unfold cutLoss
  ring

end GaussCircle.Arc.Horizontal
