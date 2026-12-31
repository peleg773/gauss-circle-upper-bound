module

public import GaussCircle.ArcPacketSynth
public import GaussCircle.ArcPacketMean

/-! The transference on p. 24 from [D, (1.7)] in the plane. Instead
of taking a limit of expanding squares, average the phase translation
of the polynomial over one period in each direction. -/
set_option maxHeartbeats 1200000
@[expose] public noncomputable section
namespace GaussCircle.Arc.Horizontal.Plane
open Finset MeasureTheory CommonPrime

def maximal (S : Finset Site) (D : Finset ℝ) (hD : D.Nonempty) (c : Site → ℂ) (p : XY) :=
  (D.sup' hD fun r => ‖poly (half S r) c p.1 p.2‖)^10

def plain (S : Finset Site) (c : Site → ℂ) (p : XY) := ‖poly S c p.1 p.2‖^10

private theorem poly_le {S T : Finset Site} (hs : T ⊆ S) (c : Site → ℂ) (x : XY) :
    ‖poly T c x.1 x.2‖ ≤ ∑ p ∈ S, ‖c p‖ := by
  refine (norm_sum_le _ _).trans ?_
  simp only [term, norm_mul, osc_norm, mul_one]
  exact sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => _root_.norm_nonneg _

theorem shift {f : XY → ℝ}
    (hf : ∀ x y, f (x+1,y) = f (x,y) ∧ f (x,y+1) = f (x,y)) (z : XY) :
    mean (fun y => f (y+z)) = mean f := by
  have row (y : ℝ) : (∫ x in Period, f ((x,y)+z)) =
      ∫ x in Period, f (x,y+z.2) :=
    shift_period (f := fun x => f (x,y+z.2)) (fun x => (hf x _).1) z.1
  simp only [mean,row]
  exact shift_period (f := fun y => ∫ x in Period, f (x,y))
    (fun y => by simp only [(fun x => (hf x y).2)]) z.2

variable {S : Finset Site} {D : Finset ℝ} {C δ : ℝ}

theorem weighted (src : Estimate C) (hD : D.Nonempty) (sep : Separated δ S D)
    (c : Site → ℂ) (y : XY) :
    (∫ x, ‖kernel δ x‖^10 * maximal S D hD c (y+x)) ≤
      (C*(1+Real.log ((D.card:ℝ)+2)))^10 * ∫ x, ‖kernel δ x‖^10 * plain S c (y+x) := by
  have h := src D hD _ (spectrum_integrable δ S c y) (spectrum_bounded δ S c y)
  have he (x : XY) :
      (D.sup' hD fun r => ‖synth (project r (spectrum δ S c y)) x‖)^10 =
        ‖kernel δ x‖^10 * maximal S D hD c (y+x) := by
    unfold maximal
    rw [mul_comm,← mul_pow,Finset.sup'_mul₀ (_root_.norm_nonneg _)]
    congr 1
    apply Finset.sup'_congr hD rfl
    intro r hr
    rw [project_spectrum sep hr, synth_spectrum, norm_mul]
    rfl
  have hp (x : XY) : ‖synth (spectrum δ S c y) x‖^10 =
      ‖kernel δ x‖^10 * plain S c (y+x) := by
    rw [synth_spectrum,norm_mul,mul_pow,mul_comm]
    rfl
  simpa only [he,hp] using h

/-- The same constant works on the torus. The proof works for any
finite set of directions whose lines miss the spectrum. -/
theorem directional (src : Estimate C) : Directional C := by
  intro S D hD avoid c
  obtain ⟨δ,hd,sep⟩ := choose_width S D avoid
  have cf : Continuous (maximal S D hD c) := by
    refine (Continuous.finset_sup'_apply (f := fun r (x : XY) =>
      ‖poly (half S r) c x.1 x.2‖) hD ?_).pow 10
    intro r _
    unfold poly term osc
    fun_prop
  have cg : Continuous (plain S c) := by
    unfold plain poly term osc
    fun_prop
  have bf : ∃ B : ℝ, ∀ x, ‖maximal S D hD c x‖ ≤ B := by
    refine ⟨(∑ p ∈ S, ‖c p‖)^10,?_⟩
    intro x
    obtain ⟨r,hr,eq⟩ := exists_mem_eq_sup' hD (fun r => ‖poly (half S r) c x.1 x.2‖)
    rw [maximal,eq,Real.norm_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (_root_.norm_nonneg _) (poly_le (filter_subset _ _) c x) _
  have bg : ∃ B : ℝ, ∀ x, ‖plain S c x‖ ≤ B := by
    refine ⟨(∑ p ∈ S, ‖c p‖)^10,?_⟩
    intro x
    rw [plain,Real.norm_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (_root_.norm_nonneg _) (poly_le (Finset.Subset.refl S) c x) _
  apply average (kernel_integrable hd) (kernel_mass hd) cf cg bf bg _ _
    (weighted src hD sep c)
  · apply shift
    intro x y
    simp only [maximal,(fun A => (periods A c x y).1),(fun A => (periods A c x y).2),and_self]
  · apply shift
    intro x y
    simp only [plain,(periods S c x y).1,(periods S c x y).2,and_self]

end GaussCircle.Arc.Horizontal.Plane
