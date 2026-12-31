module

public import GaussCircle.Classical
public import GaussCircle.SmallH

/-! The derivative estimates settle an explicit part of §7 directly.
Here we use the exponent certificate only on the complementary ranges. -/
@[expose] public noncomputable section
namespace GaussCircle

def Remaining (p m : ℝ) : Prop :=
  13/21 < p ∧ 13/7 < p + 3*m ∧ 2/63 < h p m

/-- Section 7 estimates still needed, restricted to retained dyads.
In addition to the explicit range restriction, only branches with the
claimed power at most θ are requested. -/
def RemainingEstimates : Prop :=
  ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, ∀ hT : 4 ≤ T,
    ∀ (f : ShortShift.Bridge.Phase) (d : ShortShift.Bridge.Block) (hd : d.valid T θ),
      let b := Prefix.block f d (by linarith) hd
      Remaining b.p b.m → ∀ a, Branch b.p b.m a → a ≤ θ → b.S ≤ C * T ^ (a + η)

theorem remaining_of_estimates (est : AnalyticEstimates) : RemainingEstimates := by
  intro η hη
  obtain ⟨C,hC,h⟩ := est η hη
  exact ⟨C,hC,fun T hT _ _ _ _ a ha _ => h T hT _ a ha⟩

theorem outside_remaining {T : ℝ} (b : Block T) (hT : 4 ≤ T)
    (hout : ¬ Remaining b.p b.m) : b.S ≤ 800000 * T ^ θ := by
  apply SmallH.block_theta b hT
  by_cases hp : b.p ≤ 13/21
  · exact .inr (.inl hp)
  by_cases hm : b.p + 3*b.m ≤ 13/7
  · exact .inr (.inr hm)
  exact .inl (le_of_not_gt fun hh => hout ⟨lt_of_not_ge hp,lt_of_not_ge hm,hh⟩)

theorem retained_of_remaining (est : RemainingEstimates) : Prefix.RetainedEstimate θ := by
  intro η hη
  obtain ⟨C,hC,H⟩ := est η hη
  refine ⟨C+800000, by positivity, fun T hT f d hd => ?_⟩
  let b := Prefix.block f d (by linarith : 0 ≤ T) hd
  rw [Prefix.prefix_eq f d (by linarith) hd]
  have ht : 1 ≤ T := by linarith
  have h0 : 0 < T := by linarith
  by_cases hr : Remaining b.p b.m
  · obtain ⟨hm,hp,hh⟩ := b.parameters hT
    obtain ⟨a,br,ha⟩ := coverage hm hp hh
    exact (H T hT f d hd hr a br ha).trans (mul_le_mul
      (by linarith : C ≤ C+800000) (Real.rpow_le_rpow_of_exponent_le ht
        (add_le_add_left ha η)) (by positivity) (by positivity))
  · exact (outside_remaining b hT hr).trans (mul_le_mul
      (by linarith : (800000:ℝ) ≤ C+800000)
      (Real.rpow_le_rpow_of_exponent_le ht (by linarith)) (by positivity) (by positivity))

/-- The remaining analytic estimates imply Proposed Theorem 1. -/
theorem radius_of_remaining (est : RemainingEstimates) : RadiusBound :=
  squared_iff_radius.mp (Prefix.disk_of_retained (by norm_num [θ]) (retained_of_remaining est))

end GaussCircle
