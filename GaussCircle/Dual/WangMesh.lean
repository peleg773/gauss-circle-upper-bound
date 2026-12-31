module

public import GaussCircle.Dual.WangSlice
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.IntermediateValue

/-! Uniformity in the length of the fifth interval in [Wa, Proposition 2.1]. -/
@[expose] public noncomputable section
namespace GaussCircle.Dual.Wang
open MeasureTheory Set

def FixedFive : Prop :=
  ∀ σ : ℝ, 0 ≤ σ → σ ≤ 4 → ∀ η : ℝ, 0 < η → ∃ K : ℝ, 1 ≤ K ∧
    ∀ J : ℕ, 0 < J → FiveLevels J ((J:ℝ)^(-σ)/4) (K*(J:ℝ)^η)

private theorem fiveBox_mono {D D' : ℝ} (h : D ≤ D') : fiveBox D ⊆ fiveBox D' := by
  have hs : side D ≤ side D' := by
    intro i
    unfold side
    split_ifs
    · exact le_rfl
    · exact mul_le_mul_of_nonneg_left h (by norm_num)
  exact Icc_subset_Icc (neg_le_neg hs) hs

-- The intermediate value argument also works for J = 1, when both endpoints coincide.
private theorem mesh_width {J D δ : ℝ} (hj : 1 ≤ J) (hd : 0 < δ)
    (hl : (J^4)⁻¹ ≤ 4*D) (hu : 4*D ≤ 1) :
    ∃ i : Fin (⌊4/δ⌋₊+1), 4*D ≤ J^(-((i.val:ℝ)*δ)) ∧
      J^(-((i.val:ℝ)*δ)) ≤ 4*D*J^δ := by
  have jp : 0 < J := zero_lt_one.trans_le hj
  have c : Continuous (fun σ : ℝ => J^(-σ)) :=
    (Real.continuous_const_rpow jp.ne').comp continuous_neg
  have h : 4*D ∈ Icc (J^(-(4:ℝ))) (J^(-(0:ℝ))) := by
    rw [Real.rpow_neg jp.le, Real.rpow_ofNat, neg_zero, Real.rpow_zero]
    exact ⟨hl, hu⟩
  obtain ⟨σ, hσ, eq⟩ := intermediate_value_Icc' (by norm_num : (0:ℝ) ≤ 4) c.continuousOn h
  have hn := Nat.floor_mono (div_le_div_of_nonneg_right hσ.2 hd.le)
  refine ⟨⟨⌊σ/δ⌋₊, Nat.lt_succ_of_le hn⟩, ?_, ?_⟩
  · rw [← eq]
    exact Real.rpow_le_rpow_of_exponent_le hj
      (neg_le_neg ((le_div_iff₀ hd).mp (Nat.floor_le (div_nonneg hσ.1 hd.le))))
  · rw [← eq, ← Real.rpow_add jp]
    apply Real.rpow_le_rpow_of_exponent_le hj
    dsimp
    linarith only [(div_lt_iff₀ hd).mp (Nat.lt_floor_add_one (σ/δ))]

/-- Spend half the exponent on the fixed estimates and half on rounding the
exponent down, which enlarges the box by at most a factor of J^(η/2). -/
theorem prop21_of_fixed (src : FixedFive) : Proposition21 := by
  intro η he
  let δ := η/2
  have hd : 0 < δ := half_pos he
  let τ (i : Fin (⌊4/δ⌋₊+1)) := (i.val:ℝ)*δ
  have hτ (i) : τ i ≤ 4 := by
    apply (le_div_iff₀ hd).mp
    exact (Nat.cast_le.mpr (Nat.le_of_lt_succ i.isLt)).trans (Nat.floor_le (by positivity))
  choose C hc hC using fun i => src (τ i) (by unfold τ; positivity) (hτ i) δ hd
  obtain ⟨m, _, hmax⟩ := Finset.exists_max_image Finset.univ C Finset.univ_nonempty
  refine ⟨C m, hc m, ?_⟩
  intro J hj D hl hu
  have j1 : 1 ≤ (J:ℝ) := by exact_mod_cast hj
  obtain ⟨i, hlo, hhi⟩ := mesh_width j1 hd hl hu
  let D' := (J:ℝ)^(-τ i)/4
  have hw : 4*D' = (J:ℝ)^(-τ i) := by unfold D'; ring
  rw [← hw] at hlo hhi
  have sub := fiveBox_mono (show D ≤ D' by linarith only [hlo])
  intro b hb t ht
  have hR := Real.one_le_rpow j1 hd.le
  have hK := hc m
  calc
    _ ≤ volume.real ({x | t < ‖weyl5 J b x‖} ∩ fiveBox D') :=
      measureReal_mono (inter_subset_inter_right _ sub)
        (measure_ne_top_of_subset inter_subset_right isCompact_Icc.measure_ne_top)
    _ ≤ C i*(J:ℝ)^δ * (4*D'*(J:ℝ)^15/t^30 + (J:ℝ)^5/t^20) := hC i J hj b hb t ht
    _ ≤ C m*(J:ℝ)^δ * (4*D*(J:ℝ)^δ*(J:ℝ)^15/t^30 + (J:ℝ)^δ*((J:ℝ)^5/t^20)) := by
      gcongr ?_ * _ * (?_ * _ / _ + ?_)
      · exact hmax i (Finset.mem_univ i)
      · exact le_mul_of_one_le_left (by positivity) hR
    _ = _ := by
      rw [show (J:ℝ)^η = (J:ℝ)^δ * (J:ℝ)^δ by
        rw [← Real.rpow_add (by positivity), show δ + δ = η from add_halves η]]
      ring

end GaussCircle.Dual.Wang
