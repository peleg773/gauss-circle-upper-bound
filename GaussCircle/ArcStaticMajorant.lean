module

public import GaussCircle.ArcSymbol
public import GaussCircle.ArcRowMajorant

/-! Integrate the pointwise reduction without requiring a separate
measurability hypothesis on variable cuts or roots. -/
set_option maxHeartbeats 1500000
@[expose] public noncomputable section
namespace GaussCircle.Arc.Third
open Real Finset MeasureTheory

def StaticMajorant (K L t C W D : ℝ) : Prop :=
  ∃ G : Point → ℝ, (∀ x ∈ window K t C, 0 ≤ G x) ∧
    IntegrableOn (fun x => G x ^ (10:ℕ)) (window K t C) ∧
    (∫ x in window K t C, G x ^ (10:ℕ)) ≤ volume.real (window K t C)*D^10 ∧
    ∀ x ∈ window K t C, ∀ u ω : ℝ, 0 < u → x = physical (x 0) (x 1) u ω →
      |ω| ≤ 2*C^2 → plainPeak K L C (x 0) (x 1) u ω / W ≤ G x

variable {K L t C W D H B : ℝ}

theorem add_majorant (bp : 0 < B) (dp : 0 < D) (hn : 0 ≤ H) (hb : H*D ≤ B)
    (G : Point → ℝ) (gi : IntegrableOn (fun x => G x ^ (10:ℕ)) (window K t C))
    (ge : (∫ x in window K t C, G x ^ (10:ℕ)) ≤ volume.real (window K t C)*D^10)
    (gm : ∀ x ∈ window K t C, ∀ u ω : ℝ, 0 < u → x = physical (x 0) (x 1) u ω →
      |ω| ≤ 2*C^2 → ∀ J : Cuts, ‖transformed K L C J (x 0) (x 1) u ω‖ / √(K*L) ≤ B+H*G x) :
    Majorant K L t C (4*B) := by
  let F (x : Point) := B^10+H^10*G x^10
  have fn (x : Point) : 0 ≤ F x := by unfold F; positivity
  let A (x : Point) := F x ^ ((↑(10:ℕ):ℝ)⁻¹)
  have ap (x : Point) : 0 ≤ A x := Real.rpow_nonneg (fn x) _
  have eq (x : Point) : A x ^ 10 = F x :=
    Real.rpow_inv_natCast_pow (fn x) (by decide : 10 ≠ 0)
  have ri : IntegrableOn (fun _ : Point => B^10) (window K t C) :=
    integrableOn_const (window_finite K t C)
  have si : IntegrableOn F (window K t C) := ri.add (gi.const_mul (H^10))
  have fe : (∫ x in window K t C, F x) ≤ 2*(volume.real (window K t C)*B^10) := by
    unfold F
    rw [integral_add ri (gi.const_mul (H^10)),integral_const_mul,setIntegral_const,smul_eq_mul,
      two_mul]
    apply add_le_add le_rfl
    apply (mul_le_mul_of_nonneg_left ge (by positivity)).trans
    rw [mul_left_comm,← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hn dp.le) hb _) measureReal_nonneg
  refine ⟨fun x => 2*A x,fun x _ => mul_nonneg (by norm_num) (ap _),?_,?_,?_⟩
  · simp_rw [mul_pow,eq]
    exact si.const_mul _
  · simp_rw [mul_pow,eq]
    rw [integral_const_mul]
    apply (mul_le_mul_of_nonneg_left fe (by positivity : 0 ≤ (2:ℝ)^10)).trans
    linarith only [show 0 ≤ volume.real (window K t C)*B^10 by positivity]
  · intro x hx u ω up e ho J
    have a : B ≤ A x := by
      rw [← pow_le_pow_iff_left₀ bp.le (ap x) (by decide : 10 ≠ 0),eq]
      exact le_add_of_nonneg_right (by positivity)
    have b : H*G x ≤ A x := by
      rcases le_total (H*G x) 0 with l|l
      · exact l.trans (ap x)
      rw [← pow_le_pow_iff_left₀ l (ap x) (by decide : 10 ≠ 0),eq,mul_pow]
      exact le_add_of_nonneg_left (by positivity)
    exact (gm x hx u ω up e ho J).trans (by linarith only [a,b])

end GaussCircle.Arc.Third
