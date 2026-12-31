module

public import GaussCircle.ArcSymbol
public import GaussCircle.ArcPatchIntegral

/-! On a short v interval all the moving reference sites are obtained
by a single angular interval cut on a fixed regular patch. -/
set_option maxHeartbeats 1500000
@[expose] public noncomputable section
namespace GaussCircle.Arc.Horizontal
open Real Finset Third

theorem restrict_angle (S : Finset Site) (I : Interval) (v x y : ℝ) (a b : Site → ℂ)
    (ha : ∀ p ∈ angular S I, a p = b p) :
    (cuts (angular S I) v).maximal a x y ≤ (cuts S v).maximal b x y := by
  obtain ⟨J,U,V,e⟩ := cuts_attained (angular S I) v a x y
  let J' : Interval := ⟨I.val ∩ J.val,I.property.inter J.property⟩
  have eq : angular (angular S I) J = angular S J' := by
    classical
    ext p
    simp only [angular,mem_filter,J',Set.mem_inter_iff,and_assoc]
  have he : poly (clip (angular (angular S I) J) v U V) a x y =
      poly (clip (angular (angular S I) J) v U V) b x y := by
    apply sum_congr rfl
    intro p hp
    have h : p ∈ angular S I := selected_sub (angular S I) v (J,U,V) hp
    rw [term,ha p h,term]
  rw [e,he,eq]
  exact le_sup' (fun A => ‖poly A b x y‖)
    (show clip (angular S J') v U V ∈ (cuts S v).sets from mem_family.mpr ⟨(J',U,V),rfl⟩)

namespace Patch
variable {P : Patch} {C c T W Y t L B a b : ℝ}

/-- Geometry for one subinterval starting at a, with width b/t². -/
structure Frame (P : Patch) (T W Y t L C c B a b : ℝ) : Prop where
  reg : P.Regular T W Y t B
  length : P.L = L
  start : P.offset = a
  one : P.symbol = (fun _ => 1)
  rad : P.radial.val = Set.Icc (1/C) C
  sl : P.slopes.val = Set.Icc (1/(2*C^2)) (2*C^2)
  lo : P.low = (Y/(8*C^2*c^2),0)
  hi : P.high = (2*C^2*c^2*Y,b)

namespace Frame
variable {K R u v ω : ℝ} (f : P.Frame T W Y t L C c B a b)
include f

theorem radial_eq (lp : 0 < L) (p : Site) :
    P.radialCoord p ∈ P.radial.val ↔ L/C ≤ (p.2:ℝ) ∧ (p.2:ℝ) ≤ C*L := by
  rw [radialCoord,f.rad,f.length,Set.mem_Icc,le_div_iff₀ lp,div_le_iff₀ lp]
  ring_nf

theorem cover_sites (g : Scales K L C t R u ω)
    (lo : a ≤ v) (hi : v ≤ a+b/t^2) (hb : b ≤ 1/(4*C^2)) :
    dualSites K L C full u v ⊆ P.S := by
  have cp := g.cp
  have tp := zero_lt_one.trans_le g.ht
  intro p hp
  obtain ⟨l,_,⟨d₁,d₂⟩,_⟩ := g.range hp
  refine (f.reg.sites p).mpr ⟨Int.cast_pos.mp (g.radial_pos hp),(f.radial_eq g.lp p).mpr l,?_⟩
  have e : P.slopeCoord p = (Third.offset v p+(v-a))*t^2 := by
    rw [slopeCoord,f.start,f.reg.scale,zpow_neg,zpow_ofNat,div_inv_eq_mul,Third.offset]
    ring
  rw [f.sl,Set.mem_Icc,e]
  have h : 1/(4*C^2) ≤ C^2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [pow_le_pow_left₀ (by norm_num) g.hc 4]
  have dv : (v-a)*t^2 ≤ b := (le_div_iff₀ (by positivity)).mp (by linarith only [hi])
  rw [show 1/(2*C^2*t^2) = 1/(2*C^2)/t^2 by ring,div_le_iff₀ (by positivity)] at d₁
  rw [le_div_iff₀ (by positivity)] at d₂
  constructor
  · linarith only [d₁,mul_le_mul_of_nonneg_right lo (sq_nonneg t)]
  · linarith only [d₂,dv,hb,h]

theorem sites_eq (g : Scales K L C t R u ω)
    (lo : a ≤ v) (hi : v ≤ a+b/t^2) (hb : b ≤ 1/(4*C^2)) :
    dualSites K L C full u v =
      angular P.S (angleCut v u g.up ⟨Set.Icc (K/C) (C*K),Set.ordConnected_Icc⟩) := by
  classical
  ext p
  rw [angular,mem_filter]
  constructor
  · intro h
    have hs := f.cover_sites g lo hi hb h
    obtain ⟨dp,k,_⟩ := (mem_dualSites g.kp g.lp g.cp g.up).mp h
    exact ⟨hs,dp,k⟩
  · rintro ⟨h,dp,k⟩
    exact (mem_dualSites g.kp g.lp g.cp g.up).mpr ⟨dp,k,
      (f.radial_eq g.lp p).mp ((f.reg.sites p).mp h).2.1,Set.mem_univ _,Set.mem_univ _,Set.mem_univ _⟩

theorem peak (g : Scales K L C t R u ω) (α : ℝ)
    (lo : a ≤ v) (hi : v ≤ a+b/t^2) (hb : b ≤ 1/(4*C^2))
    (y : ℝ × ℝ) (hu : y.1*P.δ/P.L = u) (hv : P.phaseOffset y = v) :
    plainPeak K L C v α u ω ≤ P.cutValue (y,ω,α) := by
  have lp : 0 < P.L := f.length.symm ▸ g.lp
  have dp : 0 < P.δ := by have tp := zero_lt_one.trans_le g.ht; rw [f.reg.scale]; positivity
  unfold plainPeak cutValue
  dsimp only
  rw [hv,f.sites_eq g lo hi hb]
  apply restrict_angle
  intro p hp
  rw [← f.sites_eq g lo hi hb] at hp
  have h : Third.offset (P.phaseOffset y) p ≠ 0 := by rw [hv]; exact (g.dp hp).ne'
  have e := plain_on_patch P y p lp dp h f.one
  rwa [hu,hv] at e

end Frame
end Patch
end GaussCircle.Arc.Horizontal
