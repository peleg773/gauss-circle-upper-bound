module

public import GaussCircle.Branches
public import GaussCircle.SamplePowers

/-! Order selection on the part of the range that reaches equation (42). -/
@[expose] public noncomputable section
namespace GaussCircle.Sampling

inductive Order where
  | twelve | eight | ten

def Order.q : Order → ℝ
  | .twelve => 12
  | .eight => 8
  | .ten => 10

/-- Check all three linear expressions in the tenth-moment bound.
This avoids any continuity assumption at v = 1/2 after rounding. -/
def Order.power : Order → ℝ → ℝ → ℝ
  | .twelve, a, b => max (2*a-b/3) 0 / 4
  | .eight, a, b => max (2*a-b/2) 0 / 4 + max (2*a-9*b/16) 0 / 8
  | .ten, a, b => max (2.464*a-b/2) (max (6*a/5-4*b/45) (26*a/15-7*b/30)) / 10

def Order.loss (o : Order) (p u : ℝ) := o.power (w p u) (y p u)

theorem Order.ge (o : Order) : 8 ≤ o.q := by cases o <;> norm_num [Order.q]

def select (p : ℝ) : Order :=
  if p ≤ 0.658 then .twelve else if p ≤ 0.6702 then .eight else .ten

/-- The hypotheses are weaker at order ten, as needed in §7.4. -/
def Order.allowed (o : Order) (p m u : ℝ) : Prop :=
  match o with
  | .twelve => 2*w p u < n p m u - rExp p m u ∧ 4*w p u ≤ y p u
  | .eight => 2*w p u < n p m u - rExp p m u ∧
      (10/3)*w p u < y p u ∧ y p u < (51/10)*w p u
  | .ten => 0.434 < v p u ∧ v p u < 0.62 ∧
      ∃ a b c, momentBudget (v p u) a b c

theorem choice {p m : ℝ} (hr : SampleRegion p m) :
    let u := max (z p m) 0
    let o := select p
    Adjusted p m u ∧ o.allowed p m u ∧ transform p m u ≤ θ ∧
      sample o.q p m u 0 + o.loss p u ≤ θ := by
  intro u o
  obtain ⟨lo,hi,_,_,_,_,hz,hp⟩ := hr
  have hu : 0 ≤ u := le_max_right _ _
  have he : u ≤ edge p := max_le hz.le (by unfold edge; linarith)
  refine ⟨adjusted lo.le hi hz.le,?_,transform_le lo.le he,?_⟩
  · unfold o select
    split
    · rename_i h
      exact ⟨stronger (by linarith) he,by unfold w y; linarith⟩
    split
    · rename_i h₁ h₂
      exact ⟨stronger h₂ he,eighth_range (by linarith) h₂ he⟩
    · have hv := (tenth_range (by linarith) hi hu hp.le).2
      exact ⟨hv.1,hv.2,cutoffs hv.1.le hv.2.le⟩
  · unfold o select
    split
    · rename_i h
      change sample 12 p m u 0 + loss12 p u ≤ θ
      rw [sample12 he]
      exact twelve_le lo.le h hu
    split
    · rename_i h₁ h₂
      change sample 8 p m u 0 + loss8 p u ≤ θ
      rw [sample8 he]
      exact (eight_lt (by linarith) h₂ hu).le
    · change sample 10 p m u 0 + Order.ten.power (w p u) (y p u) ≤ θ
      rw [sample_zero he]
      simp only [Order.power,transform,h,n,gap,w,y,θ,max_def]
      split_ifs <;> linarith

end GaussCircle.Sampling
