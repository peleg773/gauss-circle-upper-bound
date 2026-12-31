module

public import GaussCircle.ArcMultipliers

/-! Any nonnegative multiplier monotone in the angle or in the
row number has operator bound at most its pointwise upper bound. -/
@[expose] public noncomputable section
namespace GaussCircle.Arc.Horizontal
open Finset

open scoped Classical

def Coordinate (f : Site → ℝ) : Prop :=
  ∀ S v J (I : Interval), ∃ J' : Cuts,
    (selected S v J).filter (fun p => f p ∈ I.val) = selected S v J'

def angle (p : Site) := (p.1:ℝ)/p.2
def radial (p : Site) := (p.2:ℝ)

namespace Coordinate
open scoped Classical

private def cap (I J : Interval) : Interval := ⟨I.val ∩ J.val,I.property.inter J.property⟩

theorem angle_coord : Coordinate angle := by
  intro S v J I
  refine ⟨(cap J.1 I,J.2),?_⟩
  ext p
  rw [mem_filter]
  simp only [selected,clip,angular,mem_filter,cap,Set.mem_inter_iff,angle]
  tauto

theorem radial_coord : Coordinate radial := by
  intro S v J I
  refine ⟨(J.1,cap J.2.1 I,J.2.2),?_⟩
  ext p
  rw [mem_filter]
  simp only [selected,clip,angular,mem_filter,cap,Set.mem_inter_iff,radial]
  tauto

theorem neg {f : Site → ℝ} (hf : Coordinate f) : Coordinate (fun p => -f p) := by
  intro S v J I
  let K : Interval := ⟨{x | -x ∈ I.val},by
    constructor
    intro a ha b hb x hx
    exact I.property.out hb ha ⟨neg_le_neg hx.2,neg_le_neg hx.1⟩⟩
  obtain ⟨J',e⟩ := hf S v J K
  exact ⟨J',e⟩

variable {S : Finset Site} {v B : ℝ} {f : Site → ℝ}

theorem mono (hf : Coordinate f) (w : Site → ℝ) (bn : 0 ≤ B)
    (hw : ∀ p ∈ S, 0 ≤ w p ∧ w p ≤ B)
    (hm : ∀ p ∈ S, ∀ q ∈ S, f p ≤ f q → w p ≤ w q) :
    Multiplier S v (fun p => (w p:ℂ)) B := by
  refine ⟨bn,fun z D dn hz J => ?_⟩
  have sub := selected_sub S v J
  refine abel_section _ f w z bn dn (fun p hp => hw p (sub hp))
    (fun p hp q hq => hm p (sub hp) q (sub hq)) (hz J) ?_
  intro r
  obtain ⟨J',e⟩ := hf S v J ⟨Set.Ioi r,Set.ordConnected_Ioi⟩
  change (selected S v J).filter (fun p => r < f p) = selected S v J' at e
  rw [e]
  exact hz J'

theorem anti (hf : Coordinate f) (w : Site → ℝ) (bn : 0 ≤ B)
    (hw : ∀ p ∈ S, 0 ≤ w p ∧ w p ≤ B)
    (hm : ∀ p ∈ S, ∀ q ∈ S, f p ≤ f q → w q ≤ w p) :
    Multiplier S v (fun p => (w p:ℂ)) B :=
  hf.neg.mono w bn hw (fun p hp q hq e => hm q hq p hp (neg_le_neg_iff.mp e))

end Coordinate
end GaussCircle.Arc.Horizontal
