module

public import GaussCircle.ArcBox
public import GaussCircle.ArcSlice

/-! Rectangular cells have the required re-averaging property.
Shared faces may be assigned to either cell, as they have measure zero. -/
@[expose] public noncomputable section
namespace GaussCircle.Arc
open MeasureTheory Function

variable {κ : Type*} {K L t c : ℝ}

theorem continuous_lineMean (i : Fin 4) (a b : ℝ) {f : Point → ℝ} (hf : Continuous f) :
    Continuous (lineMean i a b f) := by
  let g := fun (y : Point) (r : ℝ) => f (update y i r)
  have hg : Continuous g.uncurry := hf.comp (continuous_fst.update i continuous_snd)
  exact (continuous_parametric_integral_of_continuous (μ := volume) hg
    (isCompact_Icc (a := a) (b := b))).div_const _

theorem mean_eq (a b : Point) (i : Fin 4) (hi : a i < b i) {f : Point → ℝ}
    (hf : Continuous f) :
    (∫ y in Set.Icc a b, lineMean i (a i) (b i) f y) = ∫ y in Set.Icc a b, f y := by
  have hs (z : Point) :
      (∫ r in Set.Icc (a i) (b i), lineMean i (a i) (b i) f (update z i r)) =
      ∫ r in Set.Icc (a i) (b i), f (update z i r) := by
    simp only [lineMean, update_idem, setIntegral_const, smul_eq_mul,
      Real.volume_real_Icc_of_le hi.le]
    exact mul_div_cancel₀ _ (sub_pos.mpr hi).ne'
  have h := continuous_lineMean i (a i) (b i) hf
  exact le_antisymm (slice_mono a b i h hf fun z => (hs z).le)
    (slice_mono a b i hf h fun z => (hs z).ge)

def Rectangular (C : Cells κ K t c) (L : ℝ) : Prop :=
  ∀ j, ∃ a b : Point, C.cell j ⊆ Set.Icc a b ∧ C.cell j =ᵐ[volume] Set.Icc a b ∧
    ∀ i, a i < b i ∧ (b i-a i)*(2*Real.pi*scale K L i) ≤ 1

theorem slices_of_rectangular {C : Cells κ K t c} (hr : Rectangular C L) :
    Slices C L := by
  intro j i
  obtain ⟨a,b,sub,eq,h⟩ := hr j
  refine ⟨a i,b i,(h i).1,(h i).2,fun x hx => ⟨(sub hx).1 i,(sub hx).2 i⟩,?_⟩
  intro f hf
  have hc := continuous_lineMean i (a i) (b i) hf
  refine ⟨(hc.continuousOn.integrableOn_compact isCompact_Icc).mono_set sub,?_⟩
  rw [Measure.restrict_congr_set eq]
  exact mean_eq a b i (h i).1 hf

theorem local_of_rectangular [Fintype κ] (hK : 0 < K) (hL : 0 < L) (ht : 0 < t)
    (hc : 2 ≤ c) {C : Cells κ K t c} (hr : Rectangular C L) : LocalBound C L 16 :=
  local_of_slices hK hL ht hc C (slices_of_rectangular hr)

end GaussCircle.Arc
