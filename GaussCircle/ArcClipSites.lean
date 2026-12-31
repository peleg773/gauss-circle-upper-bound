module

public import GaussCircle.ArcClipTransfer
public import GaussCircle.ArcHorizontal

/-! Remove the dyadic row labels. The reference point determines its
own bin, including when it lies on a bin boundary. -/
set_option maxHeartbeats 1100000
@[expose] public noncomputable section
namespace GaussCircle.Arc.Third
open Real Finset Horizontal
open scoped Classical

abbrev Tagged := Σ _ : ℤ × ℤ, ℤ

def untag (a : Tagged) : Site := (a.2,a.1.2)

def tagged (K L C : ℝ) (J : Cuts) (u v : ℝ) : Finset Tagged :=
  (Third.labels L C).sigma fun r => reference K L C J r u v

def dualSites (K L C : ℝ) (J : Cuts) (u v : ℝ) := (tagged K L C J u v).image untag

def offset (v : ℝ) (p : Site) : ℝ := (p.1:ℝ)/p.2-v

def marker (K C u v : ℝ) (p : Site) : Tagged :=
  ⟨(⌊kZero u (offset v p)/(K/C)⌋,p.2),p.1⟩

variable {K L C u v : ℝ} {J : Cuts} {a : Tagged} {p : Site}

theorem marker_back (h : a ∈ tagged K L C J u v) : marker K C u v (untag a) = a := by
  rcases a with ⟨⟨b,l⟩,q⟩
  have e : ⌊kZero u ((q:ℝ)/l-v)/(K/C)⌋ = b :=
    (mem_filter.mp (mem_sigma.mp h).2).2.2.2.2.2.2
  simp only [marker,offset,untag,e]

theorem reference_sites (K L C : ℝ) (J : Cuts) (v α u ω : ℝ) :
    referenceSum K L C J v α u ω =
      ∑ p ∈ dualSites K L C J u v, response p.2 α u v ω p.1 := by
  have hi : Set.InjOn untag ↑(tagged K L C J u v) := by
    intro a ha b hb e
    exact (marker_back ha).symm.trans ((congrArg (marker K C u v) e).trans (marker_back hb))
  rw [dualSites,sum_image hi,tagged,sum_sigma]
  rfl

theorem mem_dualSites (kp : 0 < K) (lp : 0 < L) (cp : 0 < C) (up : 0 < u) :
    p ∈ dualSites K L C J u v ↔
      0 < offset v p ∧ (K/C ≤ kZero u (offset v p) ∧ kZero u (offset v p) ≤ C*K) ∧
      (L/C ≤ (p.2:ℝ) ∧ (p.2:ℝ) ≤ C*L) ∧ kZero u (offset v p) ∈ J.1.val ∧
      (p.2:ℝ) ∈ J.2.1.val ∧ (p.2:ℝ)/√(kZero u (offset v p)) ∈ J.2.2.val := by
  rw [dualSites,mem_image]
  constructor
  · rintro ⟨⟨r,q⟩,h,rfl⟩
    obtain ⟨_,dp,⟨k,l⟩,s,i,j,_⟩ := mem_filter.mp (mem_sigma.mp h).2
    exact ⟨dp,k,l,s,i,j⟩
  · rintro ⟨dp,k,l,s,i,j⟩
    let x := kZero u (offset v p)
    have hp := (div_pos lp cp).trans_le l.1
    have xp := (div_pos kp cp).trans_le k.1
    have hx : x ∈ realRow K L C J (marker K C u v p).1 := ⟨⟨k,l⟩,s,i,j,rfl⟩
    refine ⟨marker K C u v p,mem_sigma.mpr ⟨?_,?_⟩,rfl⟩
    · change (⌊x/(K/C)⌋,p.2) ∈ Third.labels L C
      rw [Third.labels,mem_product,mem_Icc,mem_Icc,Int.le_floor,Int.cast_one]
      refine ⟨⟨(one_le_div (by positivity)).mpr k.1, Int.floor_mono ?_⟩,?_,Int.le_floor.mpr l.2⟩
      · rw [div_le_iff₀ (by positivity),show C^2*(K/C) = C*K by field_simp]
        exact k.2
      · have : 0 < p.2 := by exact_mod_cast hp
        omega
    · exact (reference_image kp lp cp up _).mpr ⟨x,hx,(flat_iff up xp hp).mpr ⟨dp,rfl⟩⟩

end GaussCircle.Arc.Third
