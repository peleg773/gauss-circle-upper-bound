module

public import GaussCircle.Static
public import GaussCircle.ArcChartBuild
public import GaussCircle.ArcChartAverage
public import GaussCircle.ArcChartCover
public import GaussCircle.ArcChartAggregate

/-! Complete the unconditional third transformation on the actual
normalized maximal prefix norm of Lemma 7. The two outstanding inputs
for that lemma are the plane inequality and the local patch estimates. -/
set_option maxHeartbeats 1800000
@[expose] public noncomputable section
namespace GaussCircle

namespace Sampling
open Arc.Horizontal Arc.Third Real MeasureTheory

theorem static_patches : StaticPatches := by
  intro C c hC hc η he
  obtain ⟨B,hb,make⟩ := Patch.make_regular C c hC hc
  let A := B + 1 + Patch.chartLoss C c
  have bp : 0 < B := by linarith
  have cp : 0 < c := by linarith
  have Cp : 0 < C := by linarith
  have sn : 0 ≤ Patch.chartLoss C c := by unfold Patch.chartLoss; positivity
  have ba : B ≤ A := by unfold A; linarith
  have ap := bp.trans_le ba
  refine ⟨A,hb.trans ba,?_⟩
  intro T W Y t K L hT hw wt hy _ ht tu hk hl valid
  have wp : 0 < W := by linarith
  have tp := zero_lt_one.trans_le ht
  have Tp : 0 < T := by linarith
  obtain ⟨kp,lp⟩ := scales_positive hw hy ht hc hk hl
  obtain ⟨low,high⟩ := product_scale hw hy ht hc hk hl
  have lk := (third_lengths hw hy ht tu hc hk hl valid).2.1
  obtain ⟨n,b,a,hn,nb,b₁,b₂,place,cover⟩ := cover_period hC ht
  have bn := le_trans (by positivity : 0 ≤ 1/(8*C^2)) b₁
  have exists_frame (j : Fin n) : ∃ P : Patch, P.Frame T W Y t L C c B (a j) b := by
    obtain ⟨P,reg,l,s,o,r,h,lo,hi⟩ := make T W Y t L hT hw wt hy ht tu hl (a j) b
      (place j).1 (place j).2 b₁ b₂
    exact ⟨P,reg,l,s,o,r,h,lo,hi⟩
  choose P frame using exists_frame
  obtain ⟨i,_,hmax⟩ := Finset.exists_max_image Finset.univ (fun j => (P j).size W (P j).maximal)
    ⟨⟨0,hn⟩,Finset.mem_univ _⟩
  refine ⟨P i,(frame i).reg.enlarge wp hy tp bp ba,fun large => ?_⟩
  apply aggregate hn P wp (D:=2*C^2)
  · intro j
    apply (frame j).average hC hc hy ht kp lp bn nb low wp bp
    have h : 1+Patch.chartLoss C c ≤ A*T^η := by
      apply le_trans (b:=A) (by unfold A; linarith only [bp])
      exact le_mul_of_one_le_right ap.le (one_le_rpow (by linarith) he.le)
    exact mul_le_mul h ((hmax j (Finset.mem_univ _)).trans (le_add_of_nonneg_left tp.le))
      ((P j).maximal_nonneg wp) (by positivity)
  · intro x hx u ω up eq ho
    obtain ⟨j,lo,hi⟩ := cover (x 0) ⟨hx.1 0,hx.2 0⟩
    have g := scales_of_physical kp lp hC ht (sq_pos_of_pos cp) lk large up ho hx eq
    exact ⟨j,(frame j).dominates g cp low high lo hi b₂ ⟨hx.1 1,hx.2 1⟩ eq⟩

theorem transformed_patches : TransformedPatches := transformed_of_static static_patches

theorem third_transform : ThirdTransform :=
  third_iff_unweighted.mpr (third_of_transformed transformed_patches)

theorem lemma7_of_plane_and_envelope
    (direction : ∃ C : ℝ, 0 < C ∧ Arc.Horizontal.Plane.Estimate C)
    (patches : EnvelopeInputs) : MomentEstimate .ten :=
  tenth_of_plane third_transform direction patches

end Sampling

/-- Keep the exponent pairs, Robert–Sargos and the original lengths.
The tenth moment now follows from two analytic inputs. -/
theorem radius_of_source_charts
    (hb : Dual.ExponentPair (1/100) (14/15))
    (wa : Dual.Wang.Proposition21)
    (levels : Dual.ProjectedLevels)
    (rs : Dual.Pair.RobertSargos)
    (ty : Dual.ExponentPair (18/199) (593/796))
    (gm : Cubic.Moment)
    (std : Standard.Estimate)
    (arcs : Sampling.PointArcs)
    (d12 : Sampling.MomentEstimate .twelve)
    (d8 : Sampling.MomentEstimate .eight)
    (direction : ∃ C : ℝ, 0 < C ∧ Arc.Horizontal.Plane.Estimate C)
    (patches : Sampling.EnvelopeInputs) : RadiusBound :=
  radius_of_sources hb wa levels rs ty gm std arcs d12 d8
    (Sampling.lemma7_of_plane_and_envelope direction patches)

/-- At the adjusted lengths, keeping the fixed cubic moment. -/
theorem radius_of_charts
    (wa : Dual.Wang.EnvelopeInput)
    (levels : Dual.Longer.ProjectedLevels)
    (gm : Cubic.Fixed.Estimate)
    (std : Standard.Estimate)
    (arcs : Sampling.PointArcs)
    (d12 : Sampling.UnweightedMoment .twelve)
    (d8 : Sampling.UnweightedMoment .eight)
    (direction : ∃ C : ℝ, 0 < C ∧ Arc.Horizontal.Plane.Estimate C)
    (patches : Sampling.EnvelopeInputs) : RadiusBound :=
  radius_of_static wa levels gm std arcs d12 d8 Sampling.static_patches direction patches

end GaussCircle
