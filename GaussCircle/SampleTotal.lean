module

public import GaussCircle.SampleData

/-! Sum (42) over denominator blocks with a common constant for the
three moment choices. Absorb all power losses into the requested ε. -/
set_option maxHeartbeats 1200000
@[expose] public noncomputable section
namespace GaussCircle.Sampling
open Finset

theorem sample_of_inputs (arcs : Arcs) (d12 : Norms .twelve)
    (d8 : Norms .eight) (d10 : Norms .ten) : SampleEstimate := by
  intro ε hε
  let η := ε/7
  have he : 0 < η := by unfold η; positivity
  obtain ⟨W,c,hW,hc,hs⟩ := arcs η he
  have cp : 0 < c := by linarith
  have all (o : Order) : Norms o := by
    cases o
    · exact d12
    · exact d8
    · exact d10
  choose A T₀ ha hl est using fun o => all o W c hW hc η he
  let B := T₀ .twelve + T₀ .eight + T₀ .ten
  have hb : 1 ≤ B := by unfold B; linarith [hl .twelve,hl .eight,hl .ten]
  have hB (o : Order) : T₀ o ≤ B := by
    unfold B
    cases o <;> linarith [hl .twelve,hl .eight,hl .ten]
  let C := c^9 + A .twelve + A .eight + A .ten
  have h9 : c^9 ≤ C := by unfold C; linarith [ha .twelve,ha .eight,ha .ten]
  have hC : 0 < C := lt_of_lt_of_le (by positivity) h9
  have ham (o : Order) : A o ≤ C := by
    unfold C
    cases o <;> linarith [ha .twelve,ha .eight,ha .ten,show 0 < c^9 by positivity]
  let F := 16*16*C^5
  have hf : 0 < F := by unfold F; positivity
  have bf : 0 < 800000*B := by linarith
  refine ⟨max (800000*B) (c*(1+c*F)),bf.trans_le (le_max_left ..),?_⟩
  intro T hT b H hh hr
  have ht : 1 ≤ T := by linarith
  have ht' : 0 < T := by linarith
  by_cases small : T ≤ B
  · have h : T^(b.p/2) ≤ B := (Real.rpow_le_self_of_one_le ht
      (by linarith [hr.2.1] : b.p/2 ≤ 1)).trans small
    exact (SmallH.block_second b hT).trans
      ((mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 800000)).trans
        ((le_max_left _ _).trans (le_mul_of_one_le_right (bf.le.trans (le_max_left ..))
          (Real.one_le_rpow ht (by unfold θ; positivity)))))
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))
  let u := max (z b.p b.m) 0
  let o := select b.p
  obtain ⟨adj,ho,htf,hθ⟩ := choice hr
  obtain ⟨d,s,hd,hb⟩ := hs T hT b H hh hr adj
  have bound (i : Fin d) : (s i).raw ≤ F*T^(θ+5*η) := by
    have hs' := est o T hT ((hB o).trans (le_of_not_ge small)) b.p b.m hr rfl adj ho _ _ _ _ _ (s i).scales
    exact (s i).bound hT hW hc he h9 o (hs'.trans (mul_le_mul_of_nonneg_right (ham o)
      (by positivity))) hθ
  have hsum : ∑ i, (s i).raw ≤ c*F*T^(θ+6*η) := by
    apply (sum_le_sum (fun i _ => bound i)).trans
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    apply (mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ F*T^(θ+5*η))).trans_eq
    rw [show θ+6*η = η+(θ+5*η) by ring,Real.rpow_add ht' η]
    ring
  have herr := Real.rpow_le_rpow_of_exponent_le ht
    (show transform b.p b.m u ≤ θ+6*η by exact htf.trans (by linarith))
  apply hb.trans
  apply (mul_le_mul_of_nonneg_left (add_le_add herr hsum) (by positivity : 0 ≤ c*T^η)).trans_eq
  rw [show θ+ε = η+(θ+6*η) by unfold η; ring,Real.rpow_add ht' η]
  ring

end GaussCircle.Sampling
