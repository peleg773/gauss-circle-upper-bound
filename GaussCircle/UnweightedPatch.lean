module

public import GaussCircle.Unweighted

/-! In Lemma 7 only the unweighted sum needs to be transformed.
The controlling patch, including its symbol, is left unchanged. -/
set_option maxHeartbeats 700000
@[expose] public noncomputable section
namespace GaussCircle

namespace Arc.Horizontal.Patch

theorem Regular.enlarge {P : Patch} {T W Y t B D : ℝ}
    (g : P.Regular T W Y t B) (hw : 0 < W) (hy : 0 < Y) (ht : 0 < t)
    (hb : 0 < B) (h : B ≤ D) : P.Regular T W Y t D := by
  have mono {a b : ℝ} (hp : 0 ≤ b) (hs : Sampling.comparable B a b) :
      Sampling.comparable D a b :=
    ⟨(div_le_div_of_nonneg_left hp hb h).trans hs.1,
      hs.2.trans (mul_le_mul_of_nonneg_right h hp)⟩
  refine ⟨mono (by positivity) g.length, g.scale, g.offsetBound.trans h,
    mono hy.le g.widthU, mono zero_le_one g.widthV, ?_,
    fun x hx => mono zero_le_one (g.radialBound x hx), ?_, g.sites, g.smooth,
    g.derivatives, g.hpos, g.bounds,
    g.hmax.trans (mul_le_mul_of_nonneg_right h (sq_nonneg _)),
    g.count.trans (mul_le_mul_of_nonneg_right h (by positivity))⟩
  · intro y hq
    obtain ⟨u,v,w⟩ := g.vertical y hq
    exact ⟨mono hy.le u,v.trans h,w⟩
  · intro s hs
    obtain ⟨u,v⟩ := g.slopeBound s hs
    exact ⟨u.trans h,fun y hq => mono zero_le_one (v y hq)⟩

end Arc.Horizontal.Patch

namespace Sampling
open Arc.Horizontal

def UnweightedThird : Prop :=
  ∀ C c : ℝ, 2 ≤ C → 2 ≤ c → ∀ η : ℝ, 0 < η → ∃ B : ℝ, 2 ≤ B ∧
    ∀ T W Y t K L : ℝ, 4 ≤ T → 2 ≤ W → W ≤ T → 0 < Y → Y ≤ W^10 →
      1 ≤ t → t ≤ c*W → comparable c K (Y*t/W) → comparable c L (W*t) →
        Order.ten.valid W Y → ∃ P : Patch, P.Regular T W Y t B ∧
          Arc.unweighted 10 K L t C ≤ B*T^η*(t + P.size W P.maximal)

theorem third_iff_unweighted : ThirdTransform ↔ UnweightedThird := by
  constructor
  · intro src C c hC hc η he
    obtain ⟨B,hb,h⟩ := src C c hC hc η he
    refine ⟨B,hb,?_⟩
    intro T W Y t K L hT hw wt hy yu ht tu hk hl valid
    obtain ⟨P,reg,est⟩ := h T W Y t K L hT hw wt hy yu ht tu hk hl valid
    exact ⟨P,reg,(Arc.unweighted_le_norm ..).trans est⟩
  · intro src C c hC hc η he
    obtain ⟨B,hb,h⟩ := src C c hC hc η he
    have cp : 1 ≤ C := by linarith
    have bp : 0 < B := by linarith
    have up : B ≤ C^7*B := le_mul_of_one_le_left bp.le (one_le_pow₀ cp)
    refine ⟨C^7*B,hb.trans up,?_⟩
    intro T W Y t K L hT hw wt hy yu ht tu hk hl valid
    obtain ⟨P,reg,est⟩ := h T W Y t K L hT hw wt hy yu ht tu hk hl valid
    obtain ⟨kp,lp⟩ := scales_positive hw hy ht hc hk hl
    refine ⟨P,reg.enlarge (by linarith) hy (by linarith) bp up,?_⟩
    apply (Arc.norm_le_unweighted (by norm_num : (0:ℝ) < 10) kp lp cp t).trans
    exact (mul_le_mul_of_nonneg_left est (zero_le_one.trans (one_le_pow₀ cp))).trans_eq
      (by simp only [mul_assoc])

end Sampling

theorem radius_of_unweighted_patches
    (wa : Dual.Wang.Proposition21)
    (levels : Dual.Longer.ProjectedLevels)
    (gm : Cubic.Moment)
    (std : Standard.Estimate)
    (arcs : Sampling.PointArcs)
    (d12 : Sampling.UnweightedMoment .twelve)
    (d8 : Sampling.UnweightedMoment .eight)
    (third : Sampling.UnweightedThird)
    (direction : ∃ C : ℝ, 0 < C ∧ Arc.Horizontal.Directional C)
    (patches : Sampling.EnvelopeInputs) : RadiusBound :=
  radius_of_adjusted_patches wa levels gm std arcs
    ((Sampling.moment_iff_unweighted _).mpr d12)
    ((Sampling.moment_iff_unweighted _).mpr d8)
    (Sampling.third_iff_unweighted.mpr third) direction patches

end GaussCircle
