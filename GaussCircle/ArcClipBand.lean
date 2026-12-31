module

public import GaussCircle.ArcClipSlope

/-! A common frequency band for the exact and reference cuts, including
every frequency changed by moving the endpoints. -/
set_option maxHeartbeats 1300000
@[expose] public noncomputable section
namespace GaussCircle.Arc.Third.Scales
open Real Finset

variable {K L C t R u ω v : ℝ} {J : Cuts} {r : ℤ × ℤ} {q : ℤ}
variable (g : Scales K L C t R u ω)
include g

theorem witness (hq : q ∈ seen (rowSet K L C J r) (slope r.2 u v ω) ∪ reference K L C J r u v) :
    ∃ x ∈ realRow K L C J r, ∃ w : ℝ, |w| ≤ |ω| ∧ slope r.2 u v w x = q := by
  rcases mem_union.mp hq with a|b
  · rw [seen] at a
    split at a
    · rename_i h
      let S := rowSet K L C J r
      let i := S.min' h
      let j := S.max' h
      have hi : (i:ℝ) ∈ realRow K L C J r := (real_lattice _).mp (S.min'_mem h)
      have hj : (j:ℝ) ∈ realRow K L C J r := (real_lattice _).mp (S.max'_mem h)
      have ij : (i:ℝ) ≤ j := Int.cast_le.mpr (S.min'_le _ (S.max'_mem h))
      have sub := (real_connected g.kp g.lp g.cp).out hi hj
      have hc : ContinuousOn (slope r.2 u v ω) (Set.Icc (i:ℝ) j) := by
        intro x hx
        have xp := (g.at_row (sub hx)).1
        apply ContinuousAt.continuousWithinAt
        unfold slope
        fun_prop (disch := positivity)
      rw [mem_Icc,Int.ceil_le,Int.le_floor] at a
      obtain ⟨x,hx,e⟩ := intermediate_value_Icc' ij hc (show (q:ℝ) ∈
        Set.Icc (slope r.2 u v ω j) (slope r.2 u v ω i) from a)
      exact ⟨x,sub hx,ω,le_rfl,e⟩
    · simp at a
  · obtain ⟨x,hx,e⟩ := (reference_image g.kp g.lp g.cp g.up q).mp b
    exact ⟨x,hx,0,by simp,by simpa [slope,flat] using e⟩

theorem band (hq : q ∈ seen (rowSet K L C J r) (slope r.2 u v ω) ∪ reference K L C J r u v) :
    let d := (q:ℝ)/r.2-v
    0 < (r.2:ℝ) ∧ 0 < d ∧ L/(4*C^3*t^2) ≤ (r.2:ℝ)*d ∧
      kZero u d ≤ 4*C*K ∧ |ω*d^2/u| ≤ 1/8 := by
  intro d
  obtain ⟨x,hx,w,hw,e⟩ := g.witness hq
  obtain ⟨xp,hp,sm,lo,_⟩ := g.at_row hx
  have up := g.up
  have cp := g.cp
  have tp := zero_lt_one.trans_le g.ht
  let a := 1-w/(2*x)
  have ha : 1/2 ≤ a ∧ a ≤ 2 := by
    have h : |w/(2*x)| ≤ 1/2 := by
      rw [abs_div,abs_of_pos (by positivity : 0 < 2*x),div_le_iff₀ (by positivity)]
      linarith only [hw,sm,xp]
    unfold a
    constructor <;> linarith only [(abs_le.mp h).1,(abs_le.mp h).2]
  have ap : 0 < a := by linarith only [ha.1]
  have eq : d = √u/√x*a := by
    unfold d
    rw [← e,slope_eq xp,size]
    unfold a
    field_simp
    ring
  have dp : 0 < d := by rw [eq]; positivity
  have hu : d^2 = u/x*a^2 := by rw [eq,mul_pow,div_pow,sq_sqrt up.le,sq_sqrt xp.le]
  refine ⟨hp,dp,?_,?_,?_⟩
  · rw [eq,← mul_assoc,← mul_div_assoc]
    have h := mul_le_mul lo ha.1 (by norm_num) (by unfold size; positivity)
    rw [show L/(4*C^3*t^2) = L/(2*C^3*t^2)*(1/2) by ring]
    exact h
  · rw [kZero,hu,show u/(u/x*a^2) = x/a^2 by field_simp,div_le_iff₀ (by positivity)]
    have h := pow_le_pow_left₀ (by norm_num) ha.1 2
    have kp := g.kp
    linarith only [hx.1.1.2,mul_le_mul_of_nonneg_left h (show 0 ≤ C*K by positivity)]
  · rw [hu,show ω*(u/x*a^2)/u = ω*a^2/x by field_simp,abs_div,abs_mul,abs_of_pos xp,
      abs_of_nonneg (sq_nonneg a),div_le_iff₀ xp]
    linarith only [mul_le_mul sm (pow_le_pow_left₀ ap.le ha.2 2) (sq_nonneg a)
      (by positivity),xp]

end GaussCircle.Arc.Third.Scales
