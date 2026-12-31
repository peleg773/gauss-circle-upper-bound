module

public import GaussCircle.ArcQuadratic

/-! The center and curvature factor for the quadratic change of variables in Lemma 7. -/

public section
namespace GaussCircle.Arc.Quadratic
open Real

theorem center {u d ω z : ℝ} (hu : 0 < u) (hd : 0 < d) (ha : |ω*d^2/u| ≤ 1/64)
    (hz : z ∈ Set.Icc (7/8) (9/8)) (he : z^3-z^2 = -(ω*d^2/u)/2) :
    let X := kStar u d z
    let s := 2*(1-z)/z
    0 < X ∧ |s| ≤ 1/16 ∧ √u = d*√X*(1+s/2) ∧ ω*√u = s*d*X*√X := by
  have zp : 0 < z := by linarith [hz.1]
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold kStar kZero
    positivity
  · have hb := (Arc.saddleRoot_bound hz.1 he).trans ha
    rw [abs_div, abs_mul, abs_of_pos zp, abs_of_pos (by norm_num : (0:ℝ) < 2),
      abs_sub_comm 1 z, div_le_iff₀ zp]
    linarith only [hb, hz.1]
  · rw [Arc.sqrt_kStar hu hd zp]
    field_simp
    ring
  · have hw : ω*d^2/u = 2*(1-z)*z^2 := by linarith only [he]
    calc
      _ = (ω*d^2/u)*(u/d^2)*√u := by field_simp
      _ = _ := by
        rw [hw, Arc.sqrt_kStar hu hd zp]
        unfold kStar kZero
        field_simp

theorem amplitude {ℓ d X s : ℝ} (hl : 0 < ℓ) (hd : 0 < d) (hx : 0 < X) (hs : |s| ≤ 1/16) :
    X*M s*(√(2*(ℓ*d*X)))⁻¹ = (√(ℓ*d*(1-s)/(2*X)))⁻¹ := by
  have sp : 0 < 1-s := by linarith [(abs_le.mp hs).2]
  unfold M
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, mul_pow, div_pow, inv_pow, inv_pow, sq_sqrt sp.le,
    sq_sqrt (by positivity), sq_sqrt (by positivity)]
  field_simp

end GaussCircle.Arc.Quadratic
