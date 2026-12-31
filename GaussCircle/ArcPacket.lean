module

public import GaussCircle.ArcDirectional
public import Mathlib.MeasureTheory.Integral.Prod

/-! The half-plane multipliers in Lemma 7. An ordinary plane spectrum
is a function on real frequencies. The frequency of a lattice site
(h,ℓ) is (ℓ,h) in the coordinates of the horizontal polynomial. -/
set_option maxHeartbeats 900000
@[expose] public noncomputable section
namespace GaussCircle.Arc.Horizontal.Plane
open MeasureTheory Finset CommonPrime

abbrev XY := ℝ × ℝ

def synth (F : XY → ℂ) (x : XY) : ℂ :=
  ∫ u, F u * osc (x.1*u.1 + x.2*u.2)

def project (r : ℝ) (F : XY → ℂ) (u : XY) : ℂ :=
  if u.2-r*u.1 < 0 then F u else 0

/-- Plane half-plane form of [D, Theorem 1, (1.7)] at p = 10. Only
bounded L¹ spectra are needed, so they also belong to L². -/
def Estimate (C : ℝ) : Prop :=
  ∀ (D : Finset ℝ) (hD : D.Nonempty) (F : XY → ℂ), Integrable F volume →
    (∃ B : ℝ, ∀ u, ‖F u‖ ≤ B) →
    (∫ x, (D.sup' hD fun r => ‖synth (project r F) x‖)^10) ≤
      (C*(1+Real.log ((D.card:ℝ)+2)))^10 * ∫ x, ‖synth F x‖^10

def origin (p : Site) : XY := (p.2,p.1)
def square (δ : ℝ) : Set XY := Set.Icc (-δ) δ ×ˢ Set.Icc (-δ) δ
def pulse (δ : ℝ) : XY → ℂ := (square δ).indicator (fun _ => 1)

def spectrum (δ : ℝ) (S : Finset Site) (c : Site → ℂ) (y u : XY) : ℂ :=
  ∑ p ∈ S, term c y.1 y.2 p * pulse δ (u-origin p)

def Separated (δ : ℝ) (S : Finset Site) (D : Finset ℝ) : Prop :=
  ∀ r ∈ D, ∀ p ∈ S, ∀ u : XY, u-origin p ∈ square δ →
    (u.2-r*u.1 < 0 ↔ (p.1:ℝ)-r*p.2 < 0)

theorem choose_width (S : Finset Site) (D : Finset ℝ)
    (h : ∀ r ∈ D, ∀ p ∈ S, (p.1:ℝ)-r*p.2 ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ Separated δ S D := by
  classical
  let f (a : ℝ × Site) := |(a.2.1:ℝ)-a.1*a.2.2|/(2*(1+|a.1|))
  obtain ⟨δ,hp,hw⟩ : ∃ δ, 0 < δ ∧ ∀ a ∈ D ×ˢ S, δ ≤ f a := by
    rcases (D ×ˢ S).eq_empty_or_nonempty with he | hn
    · exact ⟨1,one_pos,by simp [he]⟩
    obtain ⟨⟨r,p⟩,ha,hm⟩ := exists_min_image (D ×ˢ S) f hn
    have nz := h r (mem_product.mp ha).1 p (mem_product.mp ha).2
    exact ⟨_,div_pos (abs_pos.mpr nz) (by positivity),hm⟩
  refine ⟨δ,hp,?_⟩
  intro r hr p hp' u hu
  have bound : δ*(2*(1+|r|)) ≤ |(p.1:ℝ)-r*p.2| :=
    (le_div_iff₀ (by positivity)).mp (hw (r,p) (mem_product.mpr ⟨hr,hp'⟩))
  have dx : |u.1-(p.2:ℝ)| ≤ δ := abs_le.mpr hu.1
  have dy : |u.2-(p.1:ℝ)| ≤ δ := abs_le.mpr hu.2
  have diff : |(u.2-r*u.1) - ((p.1:ℝ)-r*p.2)| < |(p.1:ℝ)-r*p.2| := by
    rw [show u.2-r*u.1-((p.1:ℝ)-r*p.2) = u.2-p.1-r*(u.1-p.2) by ring]
    apply lt_of_le_of_lt (abs_sub _ _)
    rw [abs_mul]
    linarith only [dy,mul_le_mul_of_nonneg_left dx (abs_nonneg r),hp,bound,
      mul_nonneg (abs_nonneg r) hp.le]
  rcases lt_or_gt_of_ne (h r hr p hp') with neg | pos
  · rw [abs_of_neg neg] at diff
    exact iff_of_true (by linarith [(abs_lt.mp diff).2]) neg
  · rw [abs_of_pos pos] at diff
    exact iff_of_false (by linarith [(abs_lt.mp diff).1]) (not_lt.mpr pos.le)

theorem project_spectrum {δ : ℝ} {S : Finset Site} {D : Finset ℝ}
    (h : Separated δ S D) {r : ℝ} (hr : r ∈ D) (c : Site → ℂ) (y : XY) :
    project r (spectrum δ S c y) = spectrum δ (half S r) c y := by
  funext u
  rw [project,spectrum,spectrum,half,sum_filter]
  trans ∑ p ∈ S, if u.2-r*u.1 < 0 then term c y.1 y.2 p * pulse δ (u-origin p) else 0
  · rw [sum_ite_irrel,sum_const_zero]
  apply sum_congr rfl
  intro p hp
  by_cases hu : u-origin p ∈ square δ
  · simp only [h r hr p hp u hu]
  · simp [pulse,Set.indicator_of_notMem hu]

end GaussCircle.Arc.Horizontal.Plane
