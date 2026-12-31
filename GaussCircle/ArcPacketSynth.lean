module

public import GaussCircle.ArcPacket
public import GaussCircle.ArcPacketLine

/-! Exact synthesis for the common square cutoff in frequency space.
Multiplication by a character translates the spectrum. -/
set_option maxHeartbeats 900000
@[expose] public noncomputable section
namespace GaussCircle.Arc.Horizontal.Plane
open MeasureTheory Finset CommonPrime

local instance : (volume : Measure XY).IsAddRightInvariant :=
  inferInstanceAs (((volume : Measure ℝ).prod volume : Measure (ℝ × ℝ)).IsAddRightInvariant)

def kernel (δ : ℝ) (x : XY) := line δ x.1 * line δ x.2

theorem kernel_integrable {δ : ℝ} (hd : 0 < δ) :
    Integrable (fun x => ‖kernel δ x‖^10) volume := by
  simp only [kernel, norm_mul, mul_pow]
  exact (line_integrable hd).mul_prod (line_integrable hd)

theorem kernel_mass {δ : ℝ} (hd : 0 < δ) :
    0 < ∫ x, ‖kernel δ x‖^10 := by
  simp only [kernel, norm_mul, mul_pow]
  exact (mul_pos (line_mass hd) (line_mass hd)).trans_eq
    (integral_prod_mul (fun x => ‖line δ x‖^10) (fun x => ‖line δ x‖^10)).symm

theorem pulse_integrable (δ : ℝ) : Integrable (pulse δ) volume :=
  (integrable_indicator_iff (isCompact_Icc.prod isCompact_Icc).measurableSet).mpr
    (integrableOn_const (isCompact_Icc.prod isCompact_Icc).measure_ne_top)

theorem pulse_shift (δ : ℝ) (p : Site) :
    Integrable (fun u : XY => pulse δ (u-origin p)) volume :=
  (measurePreserving_sub_right volume (origin p)).integrable_comp_of_integrable (pulse_integrable δ)

theorem synth_pulse (δ : ℝ) (x : XY) : synth (pulse δ) x = kernel δ x := by
  have hi : MeasurableSet (square δ) := measurableSet_Icc.prod measurableSet_Icc
  unfold synth pulse
  simp only [← Set.indicator_mul_left _ (fun _ => (1:ℂ))
    (fun u : XY => osc (x.1*u.1+x.2*u.2)),one_mul]
  rw [integral_indicator hi,square]
  simp only [osc_add]
  change (∫ u : XY, osc (x.1*u.1)*osc (x.2*u.2)
    ∂((volume : Measure ℝ).prod volume).restrict
      (Set.Icc (-δ) δ ×ˢ Set.Icc (-δ) δ)) = _
  rw [← Measure.prod_restrict]
  exact integral_prod_mul (fun a => osc (x.1*a)) (fun b => osc (x.2*b))

theorem modulate (δ : ℝ) (p : Site) (x : XY) :
    (∫ u : XY, pulse δ (u-origin p) * osc (x.1*u.1 + x.2*u.2)) =
      kernel δ x * osc (x.1*p.2+x.2*p.1) := by
  rw [← integral_add_right_eq_self _ (origin p), ← synth_pulse, synth, ← integral_mul_const]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  dsimp only
  rw [add_sub_cancel_right]
  simp only [Prod.fst_add,Prod.snd_add,origin,mul_assoc,← osc_add]
  congr 2
  ring

theorem spectrum_integrable (δ : ℝ) (S : Finset Site) (c : Site → ℂ) (y : XY) :
    Integrable (spectrum δ S c y) volume :=
  integrable_finsetSum _ (fun p _ => (pulse_shift δ p).const_mul (term c y.1 y.2 p))

theorem spectrum_bounded (δ : ℝ) (S : Finset Site) (c : Site → ℂ) (y : XY) :
    ∃ B : ℝ, ∀ u, ‖spectrum δ S c y u‖ ≤ B := by
  refine ⟨∑ p ∈ S, ‖c p‖,fun u => (norm_sum_le _ _).trans (sum_le_sum fun p _ => ?_)⟩
  rw [norm_mul,term,norm_mul,osc_norm,mul_one]
  apply mul_le_of_le_one_right (_root_.norm_nonneg _)
  by_cases h : u-origin p ∈ square δ <;> simp [pulse,h]

theorem synth_spectrum (δ : ℝ) (S : Finset Site) (c : Site → ℂ) (y x : XY) :
    synth (spectrum δ S c y) x = poly S c (y.1+x.1) (y.2+x.2) * kernel δ x := by
  have hi (p : Site) : Integrable (fun u : XY =>
      term c y.1 y.2 p * pulse δ (u-origin p) * osc (x.1*u.1+x.2*u.2)) volume := by
    simp_rw [mul_comm _ (osc _)]
    refine ((pulse_shift δ p).const_mul (term c y.1 y.2 p)).bdd_mul
      (show Continuous (fun u : XY => osc (x.1*u.1+x.2*u.2)) by unfold osc; fun_prop).aestronglyMeasurable
      (Filter.Eventually.of_forall fun u => (osc_norm _).le)
  simp only [synth,spectrum,poly,sum_mul]
  rw [integral_finsetSum _ (fun p _ => hi p)]
  refine sum_congr rfl fun p _ => ?_
  simp only [mul_assoc,integral_const_mul,modulate]
  unfold term
  rw [show (y.1+x.1)*p.2+(y.2+x.2)*p.1 = y.1*p.2+y.2*p.1+(x.1*p.2+x.2*p.1) by ring,
    osc_add (y.1*p.2+y.2*p.1) (x.1*p.2+x.2*p.1)]
  ring

end GaussCircle.Arc.Horizontal.Plane
