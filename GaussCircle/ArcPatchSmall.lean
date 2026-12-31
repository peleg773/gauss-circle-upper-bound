module

public import GaussCircle.ArcPatchMoment

/-! Uniform control of the bounded range of W in Proposition 2.
All possible sites lie in a fixed integer square in this range. -/
set_option maxHeartbeats 1400000
@[expose] public noncomputable section
namespace GaussCircle.Arc.Horizontal.Patch
open MeasureTheory CommonPrime Envelope

variable {P : Patch} {B c T W Y t R : ℝ}

def box (B c R : ℝ) : Finset Site :=
  let N := ⌈2*B^3*c*R^2⌉
  Finset.Icc (-N) N ×ˢ Finset.Icc (-N) N

theorem sites_bounded (g : P.Regular T W Y t B) (hb : 2 ≤ B) (hc : 2 ≤ c)
    (hw : 2 ≤ W) (hw' : W ≤ R) (lo : 1 ≤ t) (hi : t ≤ c*W) :
    P.S ⊆ box B c R := by
  have bp : 0 < B := by linarith
  have cp : 0 < c := by linarith
  have wp : 0 < W := by linarith
  have tp : 0 < t := by linarith
  have lp : 0 < P.L := (show 0 < W*t/B by positivity).trans_le g.length.1
  have dp : 0 < P.δ := by rw [g.scale]; positivity
  have du : P.δ ≤ 1 := by
    rw [g.scale,zpow_neg,zpow_ofNat,← one_div,div_le_one (by positivity)]
    exact one_le_pow₀ lo
  intro p hp
  obtain ⟨pos,rad,sl⟩ := (g.sites p).mp hp
  have pp : 0 < (p.2:ℝ) := Int.cast_pos.mpr pos
  have lu : (p.2:ℝ) ≤ B^2*c*R^2 := by
    have a := (div_le_iff₀ lp).mp (g.radialBound _ rad).2
    calc
      _ ≤ B*1*P.L := a
      _ ≤ B*1*(B*(W*(c*W))) := by
        apply mul_le_mul_of_nonneg_left (g.length.2.trans _) (by positivity)
        gcongr
      _ = B^2*c*W^2 := by ring
      _ ≤ _ := by gcongr
  have su : |(p.1:ℝ)/p.2| ≤ 2*B := by
    have eq : (p.1:ℝ)/p.2 = P.offset + P.δ*P.slopeCoord p := by
      unfold slopeCoord
      field_simp
      ring
    rw [eq]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_pos dp,two_mul]
    exact add_le_add g.offsetBound ((mul_le_of_le_one_left (abs_nonneg _) du).trans
      (g.slopeBound _ sl).1)
  rw [abs_div,abs_of_pos pp,div_le_iff₀ pp] at su
  have a : |(p.1:ℝ)| ≤ 2*B^3*c*R^2 :=
    su.trans ((mul_le_mul_of_nonneg_left lu (by positivity : 0 ≤ 2*B)).trans_eq (by ring))
  have b : |(p.2:ℝ)| ≤ 2*B^3*c*R^2 := by
    rw [abs_of_pos pp]
    exact (le_mul_of_one_le_left pp.le (show 1 ≤ 2*B by linarith)).trans
      ((mul_le_mul_of_nonneg_left lu (by positivity : 0 ≤ 2*B)).trans_eq (by ring))
  have bound (z : ℤ) (hz : |(z:ℝ)| ≤ 2*B^3*c*R^2) :
      z ∈ Finset.Icc (-⌈2*B^3*c*R^2⌉) ⌈2*B^3*c*R^2⌉ := by
    rw [Finset.mem_Icc,← abs_le]
    exact_mod_cast hz.trans (Int.le_ceil _)
  exact Finset.mem_product.mpr ⟨bound _ a,bound _ b⟩

theorem crude (g : P.Regular T W Y t B) (hb : 2 ≤ B) (hc : 2 ≤ c)
    (hw : 2 ≤ W) (hw' : W ≤ R) (yp : 0 < Y) (lo : 1 ≤ t) (hi : t ≤ c*W) :
    P.size W P.plain ≤ ((box B c R).card:ℝ) := by
  let := P.prob (P.volume_pos (by linarith : 0 < B) yp g)
  let M := ((box B c R).card:ℝ)
  have mn : 0 ≤ M := Nat.cast_nonneg _
  have h (z : Domain) : ‖P.polynomial z‖ ≤ M := by
    apply le_trans _ (Nat.cast_le (α:=ℝ) |>.mpr (Finset.card_le_card
      (sites_bounded g hb hc hw hw' lo hi)))
    unfold polynomial poly
    have len : (P.S.card:ℝ) = ∑ _ ∈ P.S, (1:ℝ) := by simp
    rw [len]
    refine norm_sum_le_of_le _ fun p _ => ?_
    simp only [term,amplitude,norm_mul,osc_norm,mul_one]
    simpa only [norm_iteratedFDeriv_zero] using
      g.derivatives 0 (by decide) (P.radialCoord p,P.slopeCoord p)
  have est : moment P.probability P.polynomial 10 ≤ M^10 := by
    have bound := integral_mono_of_nonneg
      (μ:=P.probability) (f:=fun z => ‖P.polynomial z‖^10)
      (Filter.Eventually.of_forall fun _ => by positivity)
      (integrable_const (M^10))
      (Filter.Eventually.of_forall fun z => pow_le_pow_left₀ (_root_.norm_nonneg _) (h z) 10)
    simpa only [moment,integral_const,probReal_univ,one_smul] using bound
  rw [norm_eq]
  apply (div_le_self (Real.rpow_nonneg (moment_nonneg ..) _) (by linarith : 1 ≤ W)).trans
  refine (Real.rpow_le_rpow (moment_nonneg ..) est (by norm_num : (0:ℝ) ≤ 1/10)).trans_eq ?_
  rw [← Real.rpow_natCast_mul mn,show (↑(10:ℕ):ℝ)*(1/10) = 1 by norm_num,Real.rpow_one]

end GaussCircle.Arc.Horizontal.Patch
