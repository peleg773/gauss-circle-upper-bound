module

public import GaussCircle.ArcHorizontal

/-! Joint measurability for the moving interval cuts in Lemma 7.
For a nonempty clipped set the outermost surviving labels can be
used as endpoints, including at ties. The remaining witnesses are
countable even though the original family of intervals is uncountable. -/
set_option maxHeartbeats 1200000
@[expose] public noncomputable section
namespace GaussCircle.Arc.Horizontal
open Set
open scoped Classical

private def fixedCuts (S R : Finset Site) : Prop :=
  ∃ K I : Interval, ∀ r : Site, r ∈ R ↔ r ∈ angular S K ∧ (r.2:ℝ) ∈ I.val

private theorem mem_cuts (S A : Finset Site) (v : ℝ) :
    A ∈ (cuts S v).sets ↔ ∃ (R : Finset Site) (p q : Site), fixedCuts S R ∧
      ∀ r : Site, r ∈ A ↔ r ∈ R ∧ lastLabel v p ≤ lastLabel v r ∧ lastLabel v r ≤ lastLabel v q := by
  constructor
  · intro hA
    obtain ⟨⟨K,I,J⟩,h⟩ := mem_family.mp hA
    rcases A.eq_empty_or_nonempty with e|e
    · refine ⟨∅,0,0,⟨K,⟨∅,ordConnected_empty⟩,?_⟩,?_⟩ <;> simp [e]
    obtain ⟨p,hp,lo⟩ := Finset.exists_min_image A (lastLabel v) e
    obtain ⟨q,hq,hi⟩ := Finset.exists_max_image A (lastLabel v) e
    have mem (r : Site) : r ∈ A ↔ r ∈ angular S K ∧ (r.2:ℝ) ∈ I.val ∧ lastLabel v r ∈ J.val := by
      rw [← h]
      exact Finset.mem_filter
    refine ⟨(angular S K).filter (fun r => (r.2:ℝ) ∈ I.val),p,q,
      ⟨K,I,fun _ => Finset.mem_filter⟩,fun r => ?_⟩
    rw [Finset.mem_filter]
    constructor
    · intro hr
      exact ⟨⟨((mem r).mp hr).1,((mem r).mp hr).2.1⟩,lo r hr,hi r hr⟩
    · rintro ⟨⟨a,b⟩,c⟩
      exact (mem r).mpr ⟨a,b,J.property.out ((mem p).mp hp).2.2 ((mem q).mp hq).2.2 c⟩
  · rintro ⟨R,p,q,⟨K,I,hr⟩,ha⟩
    apply mem_family.mpr
    refine ⟨(K,I,⟨Icc (lastLabel v p) (lastLabel v q), ordConnected_Icc⟩),?_⟩
    ext r
    simp only [clip,Finset.mem_filter,ha,hr,mem_Icc,and_assoc]

private theorem mex {α β : Type*} [MeasurableSpace α] [Countable β] {P : α → β → Prop}
    (h : ∀ b, MeasurableSet {x | P x b}) : MeasurableSet {x | ∃ b, P x b} := by
  rw [ofPred_exists]
  exact MeasurableSet.iUnion h

private theorem mall {α β : Type*} [MeasurableSpace α] [Countable β] {P : α → β → Prop}
    (h : ∀ b, MeasurableSet {x | P x b}) : MeasurableSet {x | ∀ b, P x b} := by
  rw [ofPred_forall]
  exact MeasurableSet.iInter h

theorem measurable_cuts (S A : Finset Site) :
    MeasurableSet {v : ℝ | A ∈ (cuts S v).sets} := by
  have ml (p : Site) : Measurable fun v => lastLabel v p := by
    unfold lastLabel
    fun_prop
  simp only [mem_cuts]
  refine mex fun R => mex fun p => mex fun q => (MeasurableSet.const _).inter ?_
  refine mall fun r => (MeasurableSet.const _).iff ?_
  exact (MeasurableSet.const _).inter ((measurableSet_le (ml p) (ml r)).inter
    (measurableSet_le (ml r) (ml q)))

theorem measurable_maximal {α : Type*} [MeasurableSpace α] (S : Finset Site)
    {v x y : α → ℝ} {c : α → Site → ℂ} (hv : Measurable v) (hx : Measurable x)
    (hy : Measurable y) (hc : ∀ p, Measurable fun z => c z p) :
    Measurable fun z => (cuts S (v z)).maximal (c z) (x z) (y z) := by
  apply measurable_of_Ioi
  intro a
  change MeasurableSet {z | a < (cuts S (v z)).maximal (c z) (x z) (y z)}
  simp only [Family.maximal,Finset.lt_sup'_iff]
  refine mex fun A => ((measurable_cuts S A).preimage hv).inter ?_
  apply measurableSet_lt measurable_const
  unfold poly term CommonPrime.osc
  fun_prop

end GaussCircle.Arc.Horizontal
