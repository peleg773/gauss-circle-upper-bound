module

public import GaussCircle.SmallHBound

/-! A van der Corput bound at the precision needed in §§7.2–7.3.
The same shift c works for every harmonic, including the two phases
with additive shifts. The error is uniform over the real interval cut. -/
set_option maxHeartbeats 800000
@[expose] public noncomputable section
namespace GaussCircle.Dual
open SmallH Finset

variable {T : ℝ} (b : Block T)

/-- Length restriction for using the transform at this precision.
Every block still needed after the second and third derivative tests
has dual length at most T^θ. -/
theorem length_le (hT : 4 ≤ T) (h : 13/7 ≤ b.p + 3*b.m) : b.p-b.m ≤ θ := by
  unfold θ
  linarith [(b.parameters hT).2.1]

theorem stationary (hT : 4 ≤ T) (hn : b.p-b.m ≤ θ) :
    ∃ c : ℝ, |c| ≤ 1 ∧
      b.S ≤ 52428800000 * T^θ +
        49 / b.H * ∑ j ∈ b.harmonics, ‖dualSum b ((j : ℝ)*T) c‖ := by
  have ht : 0 < T := by linarith
  have hbase : 1 ≤ T := by linarith
  have hh : 0 < b.H := by linarith [b.Hge]
  have hθ : 0 < T^θ := by positivity
  obtain ⟨c,a,hc,he⟩ := phase_form b.phase 1 T
  refine ⟨c,hc,?_⟩
  by_cases hw : 65536 ≤ width b
  · obtain ⟨hm,hp,hl⟩ := b.parameters hT
    unfold h at hl
    have h₁ : b.m ≤ b.p := by linarith
    have h₂ : b.p ≤ 2*b.m := by unfold θ at hn; linarith
    have hb : budget b ≤ T^θ := budget_le hbase θ hn (by unfold θ; linarith)
    let E := 210040000 * T^θ
    have ep : 0 ≤ E := by unfold E; positivity
    have inner (j : ℤ) (hj : j ∈ b.harmonics) :
        ‖∑ i ∈ b.indices, e ((j : ℝ)*b.phase.eval T i)‖ ≤
          E + 49 * ‖dualSum b ((j : ℝ)*T) c‖ := by
      obtain ⟨hlo,hhi⟩ := (b.mem_harmonics j).mp hj
      have d : Middle b ((j:ℝ)*T) c := ⟨hT,h₁,h₂,mul_le_mul_of_nonneg_right hlo ht.le,
        by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (hhi.le.trans b.prefix_hi) ht.le,
        hc,hw⟩
      have eq (i : ℤ) : (j:ℝ)*b.phase.eval T i = (j:ℝ)*T/(4*i+c) + j*a := by
        have hi := he i
        rw [one_mul,one_mul] at hi
        rw [hi,mul_add,← mul_div_assoc]
      simp only [eq]
      exact (d.reciprocal (j*a)).trans
        (add_le_add (mul_le_mul_of_nonneg_left hb (by norm_num)) le_rfl)
    have g := norm_sum_le_of_le b.harmonics inner
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum] at g
    have g' := g.trans (add_le_add (mul_le_mul_of_nonneg_right (harmonics_card b) ep) le_rfl)
    unfold Block.S
    apply (mul_le_mul_of_nonneg_left g' (by positivity : 0 ≤ 1/b.H)).trans
    unfold E
    rw [mul_add, ← mul_assoc, show 1/b.H * (2*b.H) = 2 by field_simp,
      ← mul_assoc (1/b.H) 49, show 1/b.H * 49 = 49/b.H by ring]
    exact add_le_add (by linarith only [hθ]) le_rfl
  · exact (narrow b hT (le_of_not_ge hw)).trans
      ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hbase hn)
        (by norm_num : (0:ℝ) ≤ 52428800000)).trans (le_add_of_nonneg_right (by positivity)))

end GaussCircle.Dual
