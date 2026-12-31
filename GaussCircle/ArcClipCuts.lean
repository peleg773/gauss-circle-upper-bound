module

public import GaussCircle.ArcClipSites

/-! The k₀ cut becomes an angular interval and the ℓ/√k₀ cut becomes
an interval in h-vℓ. The two intervals are common to every row. -/
@[expose] public noncomputable section
namespace GaussCircle.Arc.Third
open Real Finset Horizontal

def angleCut (v u : ℝ) (hu : 0 < u) (I : Interval) : Interval :=
  ⟨{s | 0 < s-v ∧ kZero u (s-v) ∈ I.val}, by
    constructor
    rintro a ⟨ap,ha⟩ b ⟨bp,hb⟩ x ⟨ax,xb⟩
    have xp : 0 < x-v := by linarith only [ap,ax]
    refine ⟨xp,I.property.out hb ha ⟨?_,?_⟩⟩
    · unfold kZero; gcongr
    · unfold kZero; gcongr⟩

def labelCut (u : ℝ) (I : Interval) : Interval :=
  ⟨{y | y/√u ∈ I.val}, by
    constructor
    rintro a ha b hb y ⟨ay,yb⟩
    exact I.property.out ha hb ⟨div_le_div_of_nonneg_right ay (sqrt_nonneg _),
      div_le_div_of_nonneg_right yb (sqrt_nonneg _)⟩⟩

theorem dualSites_eq {K L C u : ℝ} (kp : 0 < K) (lp : 0 < L) (cp : 0 < C) (up : 0 < u)
    (J : Cuts) (v : ℝ) :
    dualSites K L C J u v =
      clip (angular (dualSites K L C full u v) (angleCut v u up J.1))
        v J.2.1 (labelCut u J.2.2) := by
  classical
  ext p
  rw [mem_dualSites kp lp cp up,clip,mem_filter,angular,mem_filter,mem_dualSites kp lp cp up]
  have hl (dp : 0 < offset v p) (hp : 0 < (p.2:ℝ)) :
      (p.2:ℝ)/√(kZero u (offset v p)) = lastLabel v p / √u := by
    have e : (p.1:ℝ)-v*p.2 = p.2*offset v p := by unfold offset; field_simp
    have pos : 0 < (p.1:ℝ)-v*p.2 := e.symm ▸ mul_pos hp dp
    rw [kZero_cut p.1 v hp up dp rfl,abs_of_pos pos,lastLabel]
  simp only [full,Set.mem_univ,and_true,angleCut,labelCut,Set.mem_ofPred_eq]
  constructor
  · rintro ⟨dp,k,l,i,j,a⟩
    rw [hl dp ((div_pos lp cp).trans_le l.1)] at a
    exact ⟨⟨⟨dp,k,l⟩,dp,i⟩,j,a⟩
  · rintro ⟨⟨⟨dp,k,l⟩,_,i⟩,j,a⟩
    exact ⟨dp,k,l,i,j,by rw [hl dp ((div_pos lp cp).trans_le l.1)]; exact a⟩

end GaussCircle.Arc.Third
