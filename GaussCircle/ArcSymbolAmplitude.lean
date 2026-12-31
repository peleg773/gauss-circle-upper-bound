module

public import GaussCircle.ArcSymbolOrder

/-! Remove the exact stationary amplitude by four one-variable
Abel summations. No regularity of the chosen intervals is needed. -/
set_option maxHeartbeats 1400000
@[expose] public noncomputable section
namespace GaussCircle.Arc.Third
open Real Finset Horizontal Coordinate

def stationaryWeight (v u ω : ℝ) (p : Site) :=
  let d := offset v p
  (√((p.2:ℝ)*d*(1-shapeS u d ω)/(2*centerX u d ω)))⁻¹

namespace Scales
variable {K L C t R u ω v : ℝ} {p : Site} (g : Scales K L C t R u ω)
include g

theorem split_weight (hp : p ∈ dualSites K L C full u v) :
    stationaryWeight v u ω p =
      √(2*xCoord v u p/offset v p) * (√(p.2:ℝ))⁻¹ *
      zCoord v u ω p * (√(1-shapeS u (offset v p) ω))⁻¹ := by
  have xp := g.xp hp
  have dp := g.dp hp
  have rp := g.radial_pos hp
  have zp : 0 < zCoord v u ω p := by linarith only [(g.z_bounds hp).1]
  have sp : 0 < 1-shapeS u (offset v p) ω := by linarith only [g.shape_bound hp]
  unfold stationaryWeight
  dsimp only
  rw [← sqrt_inv,inv_div]
  conv_rhs =>
    rw [← sqrt_inv,← sqrt_inv,← sqrt_mul (by positivity),
      ← sqrt_sq zp.le,← sqrt_mul (by positivity),← sqrt_mul (by positivity)]
  change √(2*(xCoord v u p * zCoord v u ω p^2)/_) = _
  congr 1
  field_simp

theorem amplitude_multiplier (v : ℝ) :
    Multiplier (dualSites K L C full u v) v (fun p => (stationaryWeight v u ω p:ℂ))
      (8*C^3*(t*√(K/L))) := by
  let S := dualSites K L C full u v
  have cp := g.cp
  have lp := g.lp
  have kp := g.kp
  have tp := zero_lt_one.trans_le g.ht
  have h₁ : Multiplier S v (fun p => (√(2*xCoord v u p/offset v p):ℂ))
      (2*C^2*t*√K) := by
    refine angle_coord.anti _ (by positivity) (fun p hp => ?_) (fun p hp q hq e => ?_)
    · refine ⟨sqrt_nonneg _,sqrt_le_iff.mpr ⟨by positivity,?_⟩⟩
      have hi := (g.range hp).2.1.2
      have lo := (g.range hp).2.2.1.1
      apply (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hi (by norm_num : (0:ℝ) ≤ 2))
        (by positivity) lo).trans
      rw [mul_pow,sq_sqrt kp.le]
      have a : C^3 ≤ C^4 := by
        exact pow_le_pow_right₀ (by linarith only [g.hc]) (by decide)
      rw [div_div_eq_mul_div,div_one]
      linarith only [mul_le_mul_of_nonneg_right a (show 0 ≤ K*t^2 by positivity)]
    · obtain ⟨a,b⟩ := g.ordered hp hq e
      have xp := g.xp hp
      exact sqrt_le_sqrt (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left b (by norm_num))
        (g.dp hp) a)
  have h₂ : Multiplier S v (fun p => (((√(p.2:ℝ))⁻¹:ℝ):ℂ)) (C/√L) := by
    refine radial_coord.anti _ (by positivity) (fun p hp => ?_) (fun p hp q _ e => ?_)
    · have pp := g.radial_pos hp
      refine ⟨by positivity,?_⟩
      rw [← one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul,
        sqrt_le_left (by positivity),mul_pow,sq_sqrt pp.le]
      linarith only [(div_le_iff₀ cp).mp (g.range hp).1.1,
        mul_le_mul_of_nonneg_right (show C ≤ C^2 by nlinarith only [g.hc]) pp.le]
    · simpa only [one_div] using one_div_le_one_div_of_le (sqrt_pos.mpr (g.radial_pos hp))
        (sqrt_le_sqrt (show (p.2:ℝ) ≤ q.2 from e))
  obtain ⟨f,hf,hm⟩ := g.z_order v
  have h₃ : Multiplier S v (fun p => (zCoord v u ω p:ℂ)) 2 :=
    hf.mono _ (by norm_num) (fun p hp => by
      obtain ⟨a,b⟩ := g.z_bounds hp
      constructor <;> linarith only [a,b]) hm
  have h₄ : Multiplier S v (fun p => (((√(1-shapeS u (offset v p) ω))⁻¹:ℝ):ℂ)) 2 := by
    refine hf.anti _ (by norm_num) (fun p hp => ?_) (fun p hp q hq e => ?_)
    · have a : 1/2 ≤ √(1-shapeS u (offset v p) ω) :=
        le_sqrt_of_sq_le (by linarith only [g.shape_bound hp])
      refine ⟨by positivity,?_⟩
      rw [← one_div,div_le_iff₀ (by linarith only [a])]
      linarith only [a]
    · have zp : 0 < zCoord v u ω p := by linarith only [(g.z_bounds hp).1]
      have zq : 0 < zCoord v u ω q := by linarith only [(g.z_bounds hq).1]
      have h := hm p hp q hq e
      rw [← one_div,← one_div (√(1-shapeS u (offset v p) ω))]
      apply one_div_le_one_div_of_le (sqrt_pos.mpr (by linarith only [g.shape_bound hp]))
      apply sqrt_le_sqrt
      apply sub_le_sub_left
      change 2*(1-zCoord v u ω q)/zCoord v u ω q ≤ 2*(1-zCoord v u ω p)/zCoord v u ω p
      rw [div_le_div_iff₀ zq zp]
      linarith only [h]
  rw [show 8*C^3*(t*√(K/L)) = 2*C^2*t*√K*(C/√L)*2*2 by rw [sqrt_div kp.le]; ring]
  refine (((h₁.mul h₂).mul h₃).mul h₄).congr (fun p hp => ?_)
  rw [g.split_weight hp]
  push_cast
  rfl

end Scales
end GaussCircle.Arc.Third
