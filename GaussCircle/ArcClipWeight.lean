module

public import GaussCircle.ArcClipBand

/-! The amplitude bound also applies to reference frequencies that were
outside the exact integer slope window. -/
set_option maxHeartbeats 1300000
@[expose] public noncomputable section
namespace GaussCircle.Arc.Third
open Real Finset VanDerCorput

theorem rootZ_spec {a : ℝ} (ha : |a| ≤ 1/8) :
    rootZ a ∈ Set.Icc (7/8) (9/8) ∧ rootZ a ^ 3 - rootZ a ^ 2 = -a/2 := by
  rw [rootZ,dite_eq_left ha]
  exact (existsUnique_saddleRoot ha).exists.choose_spec

variable {K L C t R u ω v : ℝ} {J : Cuts} {r : ℤ × ℤ} {q : ℤ}
namespace Scales
variable (g : Scales K L C t R u ω)
include g

theorem weight (α : ℝ)
    (hq : q ∈ seen (rowSet K L C J r) (slope r.2 u v ω) ∪ reference K L C J r u v) :
    ‖response r.2 α u v ω q‖ ≤ 16*C^2*(t*√(K/L)) := by
  let d := (q:ℝ)/r.2-v
  let z := rootZ (ω*d^2/u)
  let X := centerX u d ω
  let s := shapeS u d ω
  obtain ⟨hp,dp,lo,hi,small⟩ := g.band hq
  change 0 < d at dp
  have hz : z ∈ Set.Icc (7/8) (9/8) := (rootZ_spec small).1
  have zp : 0 < z := by linarith only [hz.1]
  have up := g.up
  have kp := g.kp
  have lp := g.lp
  have cp := g.cp
  have tp := zero_lt_one.trans_le g.ht
  have hd : 0 < kZero u d := by unfold kZero; positivity
  have xp : 0 < X := mul_pos hd (pow_pos zp 2)
  have xu : X ≤ 8*C*K := by
    change kZero u d*z^2 ≤ _
    have zu : z^2 ≤ 2 := by nlinarith only [hz.2,zp]
    exact (mul_le_mul hi zu (sq_nonneg z) (by positivity)).trans_eq (by ring)
  have sl : 1/2 ≤ 1-s := by
    change 1/2 ≤ 1-2*(1-z)/z
    rw [le_sub_comm,div_le_iff₀ zp]
    linarith only [hz.1]
  have den : L/(8*C^3*t^2) ≤ r.2*d*(1-s) := by
    rw [show L/(8*C^3*t^2) = L/(4*C^3*t^2)*(1/2) by ring]
    exact mul_le_mul lo sl (by norm_num) (by positivity)
  have sp : 0 < (r.2:ℝ)*d*(1-s) := lt_of_lt_of_le (by positivity) den
  unfold response
  simp only [norm_mul,norm_e,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (sqrt_nonneg _))]
  rw [← sqrt_inv,inv_div]
  apply sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  calc
    2*X/((r.2:ℝ)*d*(1-s)) ≤ 2*(8*C*K)/(L/(8*C^3*t^2)) := by gcongr
    _ = 128*C^4*t^2*(K/L) := by field_simp; norm_num
    _ ≤ (16*C^2*(t*√(K/L)))^2 := by
      rw [mul_pow,mul_pow t,sq_sqrt (by positivity)]
      linarith only [show 0 ≤ C^4*t^2*(K/L) by positivity]

end Scales
end GaussCircle.Arc.Third
