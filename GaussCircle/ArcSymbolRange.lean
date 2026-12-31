module

public import GaussCircle.ArcClipPolynomial

/-! Uniform slope and saddle bounds on the entire uncut reference set. -/
set_option maxHeartbeats 1300000
@[expose] public noncomputable section
namespace GaussCircle.Arc.Third
open Real Finset Horizontal

def zCoord (v u ω : ℝ) (p : Site) := rootZ (ω * offset v p ^ 2 / u)
def xCoord (v u : ℝ) (p : Site) := kZero u (offset v p)

theorem rootZ_anti {a b : ℝ} (ha : |a| ≤ 1/8) (hb : |b| ≤ 1/8) (h : a ≤ b) :
    rootZ b ≤ rootZ a := by
  obtain ⟨⟨a₁,_⟩,ea⟩ := rootZ_spec ha
  obtain ⟨⟨b₁,_⟩,eb⟩ := rootZ_spec hb
  have hp : 0 < rootZ b ^ 2 + rootZ a * rootZ b + rootZ a ^ 2 - rootZ b - rootZ a := by
    linarith only [mul_le_mul a₁ b₁ (by norm_num) (by linarith),
      sq_nonneg (rootZ a - 1/2),sq_nonneg (rootZ b - 1/2)]
  apply le_of_mul_le_mul_right _ hp
  linarith only [ea,eb,h]

namespace Scales
variable {K L C t R u ω v : ℝ} {p : Site} (g : Scales K L C t R u ω)
include g

theorem range (h : p ∈ dualSites K L C full u v) :
    (L/C ≤ (p.2:ℝ) ∧ (p.2:ℝ) ≤ C*L) ∧
    (K/C ≤ xCoord v u p ∧ xCoord v u p ≤ C*K) ∧
    (1/(2*C^2*t^2) ≤ offset v p ∧ offset v p ≤ C^2/t^2) ∧
    |ω*offset v p^2/u| ≤ 1/8 ∧ zCoord v u ω p ∈ Set.Icc (7/8) (9/8) := by
  have cp := g.cp
  have lp := g.lp
  have kp := g.kp
  have up := g.up
  have tp := zero_lt_one.trans_le g.ht
  obtain ⟨dp,⟨xl,xh⟩,l,_⟩ := (mem_dualSites kp lp cp up).mp h
  let x := xCoord v u p
  have xp : 0 < x := (div_pos kp cp).trans_le xl
  have xx : K ≤ C*x := by rw [mul_comm]; exact (div_le_iff₀ cp).mp xl
  have hx : offset v p*√x = √u := by
    change offset v p*√(u/offset v p^2) = _
    rw [sqrt_div up.le,sqrt_sq dp.le,mul_div_cancel₀ _ dp.ne']
  have cc : C ≤ C^2 := by nlinarith only [g.hc]
  have a : √x ≤ C*√K := by
    rw [sqrt_le_left (by positivity),mul_pow,sq_sqrt kp.le]
    exact xh.trans (mul_le_mul_of_nonneg_right cc kp.le)
  have b : √K ≤ C*√x := by
    rw [sqrt_le_left (by positivity),mul_pow,sq_sqrt xp.le]
    exact xx.trans (mul_le_mul_of_nonneg_right cc xp.le)
  have sm : |ω * offset v p ^ 2 / u| ≤ 1/8 := by
    rw [show ω * offset v p ^ 2 / u = ω/x by unfold x xCoord kZero; field_simp,
      abs_div,abs_of_pos xp,div_le_iff₀ xp]
    apply le_of_mul_le_mul_right _ cp
    linarith only [g.large,xx,mul_le_mul_of_nonneg_right g.small cp.le,
      show 0 < C^3 by positivity]
  refine ⟨l,⟨xl,xh⟩,⟨?_,?_⟩,sm,(rootZ_spec sm).1⟩
  · apply le_of_mul_le_mul_right _ (sqrt_pos.mpr xp)
    rw [hx]
    refine (mul_le_mul_of_nonneg_left a (by positivity : 0 ≤ 1/(2*C^2*t^2))).trans ?_
    exact le_trans (le_of_eq (by field_simp)) g.lower
  · apply le_of_mul_le_mul_right _ (sqrt_pos.mpr xp)
    rw [hx]
    exact g.upper.trans ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left b cp.le)
      (sq_nonneg t)).trans_eq (by ring))

end Scales
end GaussCircle.Arc.Third
