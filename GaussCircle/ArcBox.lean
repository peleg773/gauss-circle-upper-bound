module

public import GaussCircle.ArcFTC

/-! Iteration of the four coordinate estimates from Hu §II.3. The
geometric input says that re-averaging any continuous function in a
single coordinate preserves its integral on a cell. -/
@[expose] public noncomputable section
namespace GaussCircle.Arc
open MeasureTheory Finset Function

variable {κ : Type*} {K L t c : ℝ}

def lineMean (i : Fin 4) (a b : ℝ) (f : Point → ℝ) (y : Point) : ℝ :=
  (∫ r in Set.Icc a b, f (update y i r)) / (b-a)

/-- A Fubini identity for the cell, independent of the exponential sums. -/
def Slices (C : Cells κ K t c) (L : ℝ) : Prop :=
  ∀ j i, ∃ a b : ℝ, a < b ∧ (b-a)*(2*Real.pi*scale K L i) ≤ 1 ∧
    (∀ x ∈ C.cell j, x i ∈ Set.Icc a b) ∧
    ∀ f : Point → ℝ, Continuous f → IntegrableOn (lineMean i a b f) (C.cell j) ∧
      (∫ y in C.cell j, lineMean i a b f y) = ∫ y in C.cell j, f y

private def fixCoords (s : Finset (Fin 4)) (x y : Point) : Point :=
  fun i => if i ∈ s then x i else y i

private theorem fix_step {s : Finset (Fin 4)} {i : Fin 4} (hi : i ∉ s)
    (x y : Point) (r : ℝ) :
    update (fixCoords (insert i s) x y) i r = fixCoords s x (update y i r) := by
  ext k
  by_cases h : k = i
  · subst k; simp [fixCoords, hi]
  · simp [fixCoords, h]

theorem local_of_slices [Fintype κ] (hK : 0 < K) (hL : 0 < L) (ht : 0 < t) (hc : 2 ≤ c)
    (C : Cells κ K t c) (hs : Slices C L) : LocalBound C L 16 := by
  intro j x hx J
  let F (s : Finset (Fin 4)) (m : Mask) (y : Point) := peak K L c m (fixCoords s x y)
  have cont (s m) : Continuous (F s m) := by
    apply (continuous_peak K L c m).comp
    apply continuous_pi
    intro i
    by_cases h : i ∈ s
    · simpa only [fixCoords, ite_eq_left h] using (continuous_const : Continuous (fun _ : Point => x i))
    · simpa only [fixCoords, ite_eq_right h] using (continuous_apply i : Continuous (fun y : Point => y i))
  let V := volume.real (C.cell j)
  have hv : 0 < V := C.volume_pos hK ht hc j
  let M (s : Finset (Fin 4)) (m : Mask) := (∫ y in C.cell j, F s m y) / V
  have step (s : Finset (Fin 4)) (i : Fin 4) (hi : i ∉ s) (m : Mask) (hm : m i = 0) :
      M (insert i s) m ≤ M s m + M s (update m i 1) := by
    obtain ⟨a,b,hab,hside,hcell,h⟩ := hs j i
    obtain ⟨hg,eg⟩ := h _ (cont s m)
    obtain ⟨hh,eh⟩ := h _ (cont s (update m i 1))
    unfold M
    rw [← add_div, ← eg, ← eh, ← integral_add hg hh]
    apply div_le_div_of_nonneg_right _ hv.le
    apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => peak_nonneg _ _ _ _ _)
      (hg.add hh)
    apply Filter.Eventually.of_forall
    intro y
    have hy : fixCoords (insert i s) x y i ∈ Set.Icc a b := by
      simpa [fixCoords] using hcell x hx
    have hline := line_average hK hL hm c _ hy hab hside
    simp only [fix_step hi, add_div] at hline
    exact hline
  have bound (s : Finset (Fin 4)) (m : Mask) (hm : ∀ i ∈ s, m i = 0) :
      M s m ≤ (2:ℝ)^s.card * ∑ n, C.avg L n j := by
    induction s using Finset.induction_on generalizing m with
    | empty =>
      have he (y : Point) : fixCoords ∅ x y = y := by ext i; simp [fixCoords]
      simpa [M, V, F, he, Cells.avg] using
        (single_le_sum (f := fun n => C.avg L n j) (fun n _ => C.avg_nonneg L n j) (mem_univ m))
    | @insert i s hi ih =>
      apply (step s i hi m (hm i (mem_insert_self _ _))).trans
      rw [card_insert_of_notMem hi, pow_succ, mul_right_comm, mul_two]
      refine add_le_add (ih m fun k hk => hm k (mem_insert_of_mem hk)) (ih _ ?_)
      intro k hk
      rw [update_of_ne (show k ≠ i by rintro rfl; contradiction)]
      exact hm k (mem_insert_of_mem hk)
  apply (prefix_le_peak K L c 0 J x).trans
  have hu := bound univ 0 (fun _ _ => rfl)
  have he (y : Point) : fixCoords univ x y = x := by ext i; simp [fixCoords]
  simp only [M, F, he, setIntegral_const, smul_eq_mul, card_univ, Fintype.card_fin] at hu
  rw [mul_comm, mul_div_cancel_right₀ _ hv.ne'] at hu
  norm_num at hu
  exact hu

end GaussCircle.Arc
