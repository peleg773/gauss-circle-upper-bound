module

public import GaussCircle.Dual.Stationary
public import GaussCircle.Dual.SharpRows

/-! Transfer from the square-root phases to the original four phases.
Absorb the sharper additive error at the precision of Theorem 1. -/
set_option maxHeartbeats 800000
@[expose] public noncomputable section
namespace GaussCircle.Dual
open Finset

variable {T : ℝ} (b : Block T) {H : ℕ}

/-- The curvature contribution on page 24. -/
theorem width_quarter (ht : 4 ≤ T) : T^(b.m-b.p/2) ≤ T^(1/4:ℝ) := by
  obtain ⟨hm,_,hh⟩ := b.parameters ht
  unfold h at hh
  exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)

/-- A single choice of dual intervals and bounded coefficients, with
the actual harmonic prefix absorbed into the coefficients. -/
theorem transform_rows (hT : 4 ≤ T) (hh : b.H = H) (hn : b.p-b.m ≤ θ) :
    ∃ (ω : ℝ) (l u : ℕ → ℕ) (a : ℕ → ℂ), |ω| ≤ 1/4 ∧
      (∀ i, ‖a i‖ ≤ 1) ∧
      (∀ i ∈ Ico H (2*H), Ico (l i) (u i) ⊆ band (T^(b.p-b.m))) ∧
      b.S ≤ 52428800000 * T^θ +
        1568 * (T^(b.m-h b.p b.m-b.p/2) * ‖rowSum T ω H l u a‖) := by
  obtain ⟨ω,l,u,a,hω,ha,hi,hs⟩ := transform_rows_sharp b hT hh
  refine ⟨ω,l,u,a,hω,ha,hi,hs.trans ?_⟩
  have ht : 0 < T := by linarith
  have hb : 1 ≤ T := by linarith
  have ht' := Real.one_le_rpow hb (show 0 ≤ θ by unfold θ; norm_num)
  have hw := (width_quarter b hT).trans (Real.rpow_le_rpow_of_exponent_le hb
    (show 1/4 ≤ θ by unfold θ; norm_num))
  have hu := Real.rpow_le_rpow_of_exponent_le hb hn
  have hl := Real.log_le_sub_one_of_pos (show 0 < 2+T^(b.p-b.m) by positivity)
  have hm : 0 ≤ T^(b.m-h b.p b.m-b.p/2) * ‖rowSum T ω H l u a‖ := by positivity
  linarith only [ht',hw,hu,hl,hm]

/-- A uniform bound on the normalized clipped rows. -/
def RowBound (H : ℕ) (B : ℝ) : Prop :=
  ∀ (ω : ℝ), |ω| ≤ 1/4 → ∀ (l u : ℕ → ℕ) (a : ℕ → ℂ), (∀ i, ‖a i‖ ≤ 1) →
    (∀ i ∈ Ico H (2*H), Ico (l i) (u i) ⊆ band (T^(b.p-b.m))) →
    T^(b.m-h b.p b.m-b.p/2) * ‖rowSum T ω H l u a‖ ≤ B

theorem block_of_rows (hT : 4 ≤ T) (hh : b.H = H) (hn : b.p-b.m ≤ θ)
    {ε C : ℝ} (he : 0 ≤ ε) (rows : RowBound b H (C*T^(θ+ε))) :
    b.S ≤ (52428800000+1568*C)*T^(θ+ε) := by
  obtain ⟨ω,l,u,a,hω,ha,hi,hs⟩ := transform_rows b hT hh hn
  have hp := Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ T)
    (by linarith : θ ≤ θ+ε)
  exact hs.trans (by linarith only [hp,rows ω hω l u a ha hi])

end GaussCircle.Dual
