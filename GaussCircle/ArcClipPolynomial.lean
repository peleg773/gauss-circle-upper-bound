module

public import GaussCircle.ArcClipCuts
public import GaussCircle.ArcPatch
import GaussCircle.Dual.Coefficients

/-! Factor the exact stationary response on the reference sites.
The multiplier still varies with the physical point. -/
set_option maxHeartbeats 1500000
@[expose] public noncomputable section
namespace GaussCircle.Arc.Third
open Real Finset Horizontal VanDerCorput CommonPrime

def moving (ℓ u d ω : ℝ) : ℂ :=
  let X := centerX u d ω
  let s := shapeS u d ω
  let z := rootZ (ω*d^2/u)
  (((√(ℓ*d*(1-s)/(2*X)))⁻¹:ℝ):ℂ) *
    osc (ℓ*ω^2*d^3/u * ((2*z-1)/(4*z^4)) - 1/8)

def coefficient (u v ω : ℝ) (p : Site) :=
  moving p.2 u (offset v p) ω * osc (p.2*u/offset v p)

def horizontalPeak (K L C v α u ω : ℝ) :=
  (cuts (dualSites K L C full u v) v).maximal (coefficient u v ω) (α-ω*v) ω

theorem coefficient_on_patch (P : Patch) (y : ℝ × ℝ) (p : Site) (ω : ℝ)
    (lp : 0 < P.L) (dp : 0 < P.δ) (h : offset (P.phaseOffset y) p ≠ 0) :
    let u := y.1*P.δ/P.L
    let v := P.phaseOffset y
    coefficient u v ω p = moving p.2 u (offset v p) ω *
      osc (P.radialCoord p*y.1/(P.slopeCoord p-y.2)) := by
  rw [P.phase_identity p y lp dp h]
  rfl

variable {K L C t R u ω v : ℝ} {J : Cuts}
namespace Scales
variable (g : Scales K L C t R u ω)
include g

theorem term_eq (α : ℝ) (p : Site) (hp : p ∈ dualSites K L C J u v) :
    response p.2 α u v ω p.1 = term (coefficient u v ω) (α-ω*v) ω p := by
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hp
  obtain ⟨lp,dp,_,_,hs⟩ := g.band (v:=v) (mem_union_right _ (mem_sigma.mp ha).2)
  obtain ⟨hz,he⟩ := rootZ_spec hs
  have zp : 0 < rootZ (ω*((a.2:ℝ)/a.1.2-v)^2/u) := by linarith only [hz.1]
  have eq := thirdPhase_dual α a.2 v lp.ne' g.up dp rfl zp he
  unfold response term coefficient moving offset centerX untag
  dsimp only
  rw [Dual.osc_eq_e,Dual.osc_eq_e,Dual.osc_eq_e,mul_assoc (G:=ℂ),mul_assoc (G:=ℂ),
    ← e_add,← e_add,eq]
  congr 2
  ring

theorem poly_eq (v α : ℝ) (J : Cuts) :
    referenceSum K L C J v α u ω =
      poly (clip (angular (dualSites K L C full u v) (angleCut v u g.up J.1))
        v J.2.1 (labelCut u J.2.2)) (coefficient u v ω) (α-ω*v) ω := by
  rw [reference_sites,← dualSites_eq g.kp g.lp g.cp g.up J v]
  exact sum_congr rfl (g.term_eq α)

theorem peak_le (v α : ℝ) (J : Cuts) :
    ‖referenceSum K L C J v α u ω‖ ≤ horizontalPeak K L C v α u ω := by
  rw [g.poly_eq v α J]
  exact le_sup' (fun S => ‖poly S (coefficient u v ω) (α-ω*v) ω‖)
    (show _ ∈ (cuts (dualSites K L C full u v) v).sets from
      mem_family.mpr ⟨(angleCut v u g.up J.1,J.2.1,labelCut u J.2.2),rfl⟩)

end Scales
end GaussCircle.Arc.Third
