module

public import GaussCircle.Dual.SharpSingle
public import GaussCircle.Dual.Amplitude

/-! The van der Corput bound of §§7.2–7.3 with the additive error
on page 27. It applies uniformly to every real interval cut. -/
set_option maxHeartbeats 1000000
@[expose] public noncomputable section
namespace GaussCircle.Dual
open Finset SmallH

variable {T : ℝ} (b : Block T) {H : ℕ}

/-- The prefactor M/(H√ρ) in the draft. -/
theorem prefactor (hT : 4 ≤ T) :
    T^(b.m-h b.p b.m-b.p/2) = T^(b.m-b.p/2)/b.H := by
  have ht : 0 < T := by linarith
  have he : T^(h b.p b.m) = b.H := by
    rw [h,add_comm,Real.rpow_sub ht,Real.rpow_one,← SmallH.HT_eq b hT,
      mul_div_cancel_right₀ _ ht.ne']
  rw [sub_right_comm,Real.rpow_sub ht,he]

/-- The exact original prefix is bounded by a single system of dual
intervals and coefficients. No bound on the dual length is needed. -/
theorem transform_rows_sharp (hT : 4 ≤ T) (hh : b.H = H) :
    ∃ (ω : ℝ) (l u : ℕ → ℕ) (a : ℕ → ℂ), |ω| ≤ 1/4 ∧
      (∀ i, ‖a i‖ ≤ 1) ∧
      (∀ i ∈ Ico H (2*H), Ico (l i) (u i) ⊆ band (T^(b.p-b.m))) ∧
      b.S ≤ 81600 * (T^(b.m-b.p/2) + Real.log (2+T^(b.p-b.m))) +
        32 * (T^(b.m-h b.p b.m-b.p/2) * ‖rowSum T ω H l u a‖) := by
  have ht : 0 < T := by linarith
  have hH : 0 < b.H := by linarith [b.Hge]
  have ep := Sharp.cost_pos b hT
  rcases b.indices.eq_empty_or_nonempty with he|hn
  · refine ⟨0,fun _ => 0,fun _ => 0,fun _ => 0,by norm_num,by simp,by simp,?_⟩
    simp only [Block.S,he,sum_empty,sum_const_zero,norm_zero,mul_zero]
    exact add_nonneg (mul_nonneg (by norm_num) ep.le) (by positivity)
  obtain ⟨r,s,g,hrs,hi,hg,hm,hh',hj⟩ := Sharp.clip b hn
  have gm : g.m = b.m := by simp only [Block.m,hm]
  have gp : g.p = b.p := by simp only [Block.p,gm,hh']
  obtain ⟨c,d,hc,he⟩ := phase_form b.phase 1 T
  obtain ⟨l,u,a,ha,hband,hd⟩ := dualSum_rows g hT (hh'.trans hh) hc
  rw [hj,gm,gp] at hd
  rw [gm,gp] at hband
  refine ⟨c/4,l,u,a,by rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 4)]; gcongr,
    ha,hband,?_⟩
  have inner (j : ℤ) (h : j ∈ b.harmonics) :
      ‖∑ i ∈ b.indices, e ((j:ℝ)*b.phase.eval T i)‖ ≤
        40800*Sharp.cost b + ‖dualSum g ((j:ℝ)*T) c‖ := by
    obtain ⟨hlo,hhi⟩ := (b.mem_harmonics j).mp h
    have hx : g.H*T ≤ (j:ℝ)*T := by rw [hh']; gcongr
    have hX : (j:ℝ)*T ≤ 2*(g.H*T) := by
      rw [hh',← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hhi.le.trans b.prefix_hi) ht.le
    have eq (i : ℤ) : (j:ℝ)*b.phase.eval T i = (j:ℝ)*T/(4*i+c) + j*d := by
      have ht' := he i
      rw [one_mul,one_mul] at ht'
      rw [ht',mul_add,← mul_div_assoc]
    simp only [eq,hi]
    simpa only [Sharp.cost,gm,gp] using Sharp.single g hT hrs hg hx hX hc (j*d)
  have hs := norm_sum_le_of_le b.harmonics inner
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at hs
  have hsum := hs.trans (add_le_add
    (mul_le_mul_of_nonneg_right (harmonics_card b) (by positivity)) hd)
  unfold Block.S
  apply (mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 1/b.H)).trans_eq
  rw [prefactor b hT]
  unfold Sharp.cost
  field_simp
  ring

end GaussCircle.Dual
