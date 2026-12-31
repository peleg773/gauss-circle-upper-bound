module

public import GaussCircle.ArcPartition

/-! Product of four equal-step partitions, reindexed by a single
finite type. Cell volumes are computed up to null boundary faces. -/
set_option maxHeartbeats 900000
@[expose] public noncomputable section
namespace GaussCircle.Arc.Grid
open MeasureTheory Set

abbrev Index (n : Fin 4 → ℕ) := ∀ i, Fin (n i)

def tile (a b : Point) {n : Fin 4 → ℕ} (j : Index n) : Set Point :=
  univ.pi fun i => slot (a i) (b i) (j i)

def corner (a b : Point) {n : Fin 4 → ℕ} (j : Index n) : Point :=
  fun i => left (a i) (b i) (j i)

def far (a b : Point) {n : Fin 4 → ℕ} (j : Index n) : Point :=
  fun i => right (a i) (b i) (j i)

variable {a b : Point} {n : Fin 4 → ℕ}

theorem tile_measurable (a b : Point) (j : Index n) : MeasurableSet (tile a b j) := by
  apply (measurableSet_pi (countable_univ)).mpr
  left
  intro i _
  unfold slot
  split
  · exact measurableSet_Icc
  · exact measurableSet_Ico

theorem tile_ae (a b : Point) (j : Index n) :
    tile a b j =ᵐ[volume] Icc (corner a b j) (far a b j) := by
  rw [← pi_univ_Icc]
  exact Measure.ae_eq_set_pi (μ := fun _ : Fin 4 => (volume : Measure ℝ))
    (fun i _ => slot_ae _ _ _)

theorem tile_subset (a b : Point) (j : Index n) :
    tile a b j ⊆ Icc (corner a b j) (far a b j) := by
  intro x hx
  have h (i) := (mem_slot _ _).mp (hx i (mem_univ i))
  exact ⟨fun i => (h i).1,fun i => (h i).2.1⟩

theorem tile_volume (hab : ∀ i, a i < b i) (hn : ∀ i, 0 < n i) (j : Index n) :
    volume.real (tile a b j) = ∏ i, step (a i) (b i) (n i) := by
  have le : corner a b j ≤ far a b j := fun i =>
    le_add_of_nonneg_right (step_pos (hab i) (hn i)).le
  rw [measureReal_congr (tile_ae ..),measureReal_def,Real.volume_Icc_pi_toReal le]
  simp [corner,far,right]

theorem product_cells {K L t c : ℝ} (n : Fin 4 → ℕ) (hn : ∀ i, 0 < n i)
    (hab : ∀ i, lower K t c i < upper K t c i)
    (hw : ∀ i, (upper K t c i-lower K t c i)*(2*Real.pi*scale K L i) ≤ n i) :
    ∃ C : Cells (Fin (Fintype.card (Index n))) K t c, Rectangular C L := by
  let a := lower K t c
  let b := upper K t c
  let e := (Fintype.equivFin (Index n)).symm
  refine ⟨⟨fun j => tile a b (e j),fun _ => tile_measurable ..,?_,?_,?_⟩,?_⟩
  · intro i j h
    have diff : e i ≠ e j := e.injective.ne h
    obtain ⟨k,hk⟩ := Function.ne_iff.mp diff
    exact disjoint_left.mpr fun x hi hj =>
      disjoint_left.mp (slot_disjoint (hab k) hk) (hi k (mem_univ _)) (hj k (mem_univ _))
  · ext x
    rw [mem_iUnion]
    constructor
    · rintro ⟨j,h⟩
      have inside (i) := slot_subset (hab i) (e j i) (h i (mem_univ i))
      exact ⟨fun i => (inside i).1,fun i => (inside i).2⟩
    · intro hx
      choose j hj using fun i => slot_cover (hab i) (hn i) (x := x i) ⟨hx.1 i,hx.2 i⟩
      refine ⟨e.symm j,?_⟩
      rw [e.apply_symm_apply]
      exact fun i _ => hj i
  · exact fun i j => (tile_volume hab hn (e i)).trans (tile_volume hab hn (e j)).symm
  · intro j
    refine ⟨corner a b (e j),far a b (e j),tile_subset ..,tile_ae ..,?_⟩
    intro i
    have hp := step_pos (hab i) (hn i)
    refine ⟨lt_add_of_pos_right _ hp,?_⟩
    have h : 0 < (n i:ℝ) := Nat.cast_pos.mpr (hn i)
    simp only [far,corner,right,add_sub_cancel_left,step,div_mul_eq_mul_div]
    exact (div_le_iff₀ h).mpr (by rw [one_mul]; exact hw i)

end GaussCircle.Arc.Grid
