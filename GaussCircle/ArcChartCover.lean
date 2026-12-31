module

public import GaussCircle.ArcChartSites
public import GaussCircle.ArcChartCost
public import GaussCircle.ArcChartMesh

/-! Each physical point is covered by a chart whose reference
polynomial controls the full moving maximum. -/
set_option maxHeartbeats 1600000
@[expose] public noncomputable section
namespace GaussCircle.Arc.Horizontal.Patch.Frame
open Real MeasureTheory Set Third

variable {P : Patch} {C c T W Y t L B a b K R u v ω : ℝ} (f : P.Frame T W Y t L C c B a b)

theorem radial_inside (g : Scales K L C t R u ω) (cp : 0 < c)
    (low : Y*t^2 ≤ c^2*(K*L)) (high : K*L ≤ c^2*(Y*t^2)) :
    Y/(8*C^2*c^2) ≤ u*L*t^2 ∧ u*L*t^2 ≤ 2*C^2*c^2*Y := by
  have Cp := g.cp
  have kp := g.kp
  have lp := g.lp
  have up := g.up
  have tp := zero_lt_one.trans_le g.ht
  have lo := pow_le_pow_left₀ (by positivity) g.lower 2
  have hi := pow_le_pow_left₀ (sqrt_nonneg _) g.upper 2
  rw [div_pow,sq_sqrt up.le,sq_sqrt kp.le,div_le_iff₀ (by positivity)] at lo
  rw [div_pow,mul_pow,sq_sqrt up.le,sq_sqrt kp.le,le_div_iff₀ (by positivity)] at hi
  constructor
  · rw [div_le_iff₀ (by positivity)]
    apply le_of_mul_le_mul_right _ (show 0 < t^2 by positivity)
    linarith only [low,mul_le_mul_of_nonneg_right lo (show 0 ≤ c^2*L by positivity),
      show 0 < C^2*c^2*u*L*t^4 by positivity]
  · apply le_of_mul_le_mul_right _ (show 0 < t^2 by positivity)
    linarith only [mul_le_mul_of_nonneg_right hi lp.le,
      mul_le_mul_of_nonneg_left high (sq_nonneg C),show 0 < u*L*t^4 by positivity]

include f

theorem dominates (g : Scales K L C t R u ω) (cp : 0 < c)
    (low : Y*t^2 ≤ c^2*(K*L)) (high : K*L ≤ c^2*(Y*t^2))
    (lo : a ≤ v) (hi : v ≤ a+b/t^2) (hb : b ≤ 1/(4*C^2))
    {α : ℝ} (ha : α ∈ Period) {x : Point} (ex : x = Third.physical v α u ω) :
    plainPeak K L C v α u ω ^ 10 ≤ P.price (2*C^2) x := by
  have lp : 0 < P.L := f.length.symm ▸ g.lp
  have tp := zero_lt_one.trans_le g.ht
  have dp : 0 < P.δ := by rw [f.reg.scale]; positivity
  obtain ⟨inv,hu,hv⟩ := P.inverse_eval lp dp g.up x ex
  have hy : P.vertical x ∈ P.Q := by
    have he : P.vertical x = (u*L*t^2, (v-a)*t^2) := by
      have h := congrArg Prod.fst (P.inverse_physical v α u ω g.up)
      change P.vertical (Third.physical v α u ω) = (u*P.L/P.δ,(v-P.offset)/P.δ) at h
      rw [ex,h,f.reg.scale,f.start,f.length,zpow_neg,zpow_ofNat,div_inv_eq_mul,div_inv_eq_mul]
    obtain ⟨l,r⟩ := radial_inside g cp low high
    rw [he,Q,f.lo,f.hi]
    exact ⟨⟨l,mul_nonneg (sub_nonneg.mpr lo) (sq_nonneg t)⟩,
      r,(le_div_iff₀ (by positivity)).mp (by linarith only [hi])⟩
  have hx : x ∈ P.chart '' P.region (2*C^2) := by
    refine ⟨(P.vertical x,ω,α),⟨hy,abs_le.mp g.small,ha⟩,?_⟩
    change Third.physical (P.phaseOffset (P.vertical x)) α ((P.vertical x).1*P.δ/P.L) ω = x
    rw [hu,hv,← ex]
  rw [price,indicator_of_mem hx,lifted,inv]
  exact pow_le_pow_left₀ (Family.nonneg ..) (f.peak g α lo hi hb _ hu hv) _

end GaussCircle.Arc.Horizontal.Patch.Frame
