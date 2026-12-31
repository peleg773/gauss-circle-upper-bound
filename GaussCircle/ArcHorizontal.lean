module

public import GaussCircle.ArcLabels
public import GaussCircle.ArcOrder

/-! The horizontal maxima in the proof of Lemma 7. The angular
cut is retained when completing the other two interval indicators. -/
set_option maxHeartbeats 1200000
@[expose] public noncomputable section
namespace GaussCircle.Arc.Horizontal
open Finset CommonPrime

structure Family where
  sets : Finset (Finset Site)
  ne : sets.Nonempty

def Family.maximal (P : Family) (c : Site → ℂ) (x y : ℝ) :=
  P.sets.sup' P.ne fun A => ‖poly A c x y‖

theorem Family.attained (P : Family) (c : Site → ℂ) (x y : ℝ) :
    ∃ A ∈ P.sets, P.maximal c x y = ‖poly A c x y‖ :=
  exists_mem_eq_sup' P.ne _

theorem Family.nonneg (P : Family) (c : Site → ℂ) (x y : ℝ) :
    0 ≤ P.maximal c x y := by
  obtain ⟨_,_,e⟩ := P.attained c x y
  rw [e]
  exact _root_.norm_nonneg _

theorem Family.cont (P : Family) (c : Site → ℂ) :
    Continuous (fun z : ℝ × ℝ => P.maximal c z.1 z.2) := by
  refine Continuous.finset_sup'_apply (f := fun A (z : ℝ × ℝ) => ‖poly A c z.1 z.2‖)
    P.ne ?_
  intro A _
  unfold poly term osc
  fun_prop

theorem periods (S : Finset Site) (c : Site → ℂ) (x y : ℝ) :
    poly S c (x+1) y = poly S c x y ∧ poly S c x (y+1) = poly S c x y := by
  constructor
  · refine sum_congr rfl fun p _ => ?_
    rw [term,term,add_mul,one_mul,add_right_comm,osc_add,osc_int,mul_one]
  · refine sum_congr rfl fun p _ => ?_
    rw [term,term,add_mul,one_mul,← add_assoc,osc_add,osc_int,mul_one]

theorem Family.periodic (P : Family) (c : Site → ℂ) (x y : ℝ) :
    P.maximal c (x+1) y = P.maximal c x y ∧ P.maximal c x (y+1) = P.maximal c x y := by
  unfold maximal
  simp only [(fun A => (periods A c x y).1),(fun A => (periods A c x y).2),and_self]

open scoped Classical in
def angular (S : Finset Site) (K : Interval) :=
  S.filter fun p => (p.1:ℝ)/p.2 ∈ K.val

def family {ι : Type} [Nonempty ι] (S : Finset Site) (f : ι → Finset Site)
    (sub : ∀ i, f i ⊆ S) : Family where
  sets := ((S.powerset.finite_toSet.subset (show Set.range f ⊆ ↑S.powerset from
    by rintro _ ⟨i,rfl⟩; exact mem_powerset.mpr (sub i)))).toFinset
  ne := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact ⟨f i,(Set.Finite.mem_toFinset _).mpr ⟨i,rfl⟩⟩

theorem mem_family {ι : Type} [Nonempty ι] {S : Finset Site} {f : ι → Finset Site}
    {sub : ∀ i, f i ⊆ S} {A : Finset Site} :
    A ∈ (family S f sub).sets ↔ ∃ i, f i = A := Set.Finite.mem_toFinset _

open scoped Classical

instance : Nonempty Interval := ⟨full.1⟩

def angles (S : Finset Site) := family S (angular S) fun _ => filter_subset _ _

def cuts (S : Finset Site) (v : ℝ) :=
  family S (fun J : Cuts => clip (angular S J.1) v J.2.1 J.2.2)
    fun _ => (filter_subset _ _).trans (filter_subset _ _)

theorem angle_le (S : Finset Site) (c : Site → ℂ) (K : Interval) (x y : ℝ) :
    ‖poly (angular S K) c x y‖ ≤ (angles S).maximal c x y :=
  le_sup' (fun A => ‖poly A c x y‖) (show angular S K ∈ (angles S).sets from
    mem_family.mpr ⟨K,rfl⟩)

theorem cuts_attained (S : Finset Site) (v : ℝ) (c : Site → ℂ) (x y : ℝ) :
    ∃ K I J : Interval,
      (cuts S v).maximal c x y = ‖poly (clip (angular S K) v I J) c x y‖ := by
  obtain ⟨A,hA,e⟩ := (cuts S v).attained c x y
  obtain ⟨⟨K,I,J⟩,rfl⟩ := mem_family.mp hA
  exact ⟨K,I,J,e⟩

theorem labels {L : ℕ} (hL : 1 ≤ L) {v : ℝ} (hv : 0 ≤ v) (hu : v ≤ 1)
    {S : Finset Site} (bd : bounded S L) :
    ∃ a b : ℤ, 0 < b ∧ 0 ≤ a ∧ a ≤ b ∧ b ≤ 4*(L:ℤ) ∧
      (∀ p ∈ S, |code a b p| ≤ ((8*L^2:ℕ):ℤ)) ∧
      ∀ p ∈ S, ∀ q ∈ S, lastLabel v p ≤ lastLabel v q ↔ code a b p ≤ code a b q := by
  obtain ⟨a,b,bp,ha,ab,hb,h⟩ := rational_order (2*L) (by omega) v hv hu
  have bl : b ≤ 4*(L:ℤ) := by omega
  refine ⟨a,b,bp,ha,ab,bl,fun p hp => code_bound ha ab bl (bd p hp),?_⟩
  intro p hp q hq
  apply h
  refine (abs_sub p.2 q.2).trans ?_
  push_cast
  linarith only [(bd p hp).2,(bd q hq).2]

end GaussCircle.Arc.Horizontal
