module

public import GaussCircle.Arc
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.MeanInequalitiesPow

/-! Hu (II.3.1), used in (42). The finite set of arcs may contain
repeated sites. We retain the exact multiplicity of each cell. -/
@[expose] public noncomputable section
namespace GaussCircle.Arc
open MeasureTheory Finset
open scoped Function

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {q K L t c A B : ℝ}

open scoped Classical in
def multiplicity (σ : ι → κ) (j : κ) : ℝ :=
  ((univ.filter fun i => σ i = j).card : ℝ)

theorem sum_by_cells (σ : ι → κ) (f : κ → ℝ) :
    ∑ i, f (σ i) = ∑ j, multiplicity σ j * f j := by
  classical
  rw [← sum_fiberwise' univ σ f]
  simp [multiplicity]

theorem sum_multiplicity (σ : ι → κ) :
    ∑ j, multiplicity σ j = Fintype.card ι := by
  simpa using (sum_by_cells σ (fun _ => 1)).symm

/-- The squared cell multiplicity counts ordered pairs. Hence any
spacing relation containing same-cell pairs suffices, including the
diagonal and all repeated arc labels. -/
theorem multiplicity_sq_le (σ : ι → κ) (R : ι → ι → Prop) [DecidableRel R]
    (hR : ∀ i j, σ i = σ j → R i j) :
    ∑ j, multiplicity σ j ^ 2 ≤ ((∑ i, (univ.filter (R i)).card : ℕ) : ℝ) := by
  classical
  simp only [sq, ← sum_by_cells σ (multiplicity σ), Nat.cast_sum]
  refine sum_le_sum fun i _ => Nat.cast_le.mpr (card_le_card ?_)
  intro j hj
  exact mem_filter.mpr ⟨mem_univ _, hR i j (mem_filter.mp hj).2.symm⟩

private theorem square_half {x : ℝ} (hx : 0 ≤ x) (q : ℝ) :
    (x ^ (q/2)) ^ 2 = x ^ q := by
  rw [← Real.rpow_two, ← Real.rpow_mul hx, div_mul_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]

/-- Power mean on the arcs at exponent q/2, then Cauchy–Schwarz on
the cells. This also works for q = 2 and empty arc sets. -/
theorem holder_cells (hq : 2 ≤ q) (σ : ι → κ) (f : κ → ℝ) (hf : ∀ j, 0 ≤ f j)
    (hB : ∑ j, multiplicity σ j ^ 2 ≤ B) :
    ∑ i, f (σ i) ≤ (Fintype.card ι : ℝ)^(1-2/q) * B^(1/q) * (∑ j, f j ^ q)^(1/q) := by
  let N := (Fintype.card ι : ℝ)
  let S := ∑ i, f (σ i)
  let V := ∑ j, f j ^ q
  have hp : 0 < q := by linarith
  have hn : 0 ≤ N := Nat.cast_nonneg _
  have hs : 0 ≤ S := sum_nonneg fun i _ => hf _
  have hv : 0 ≤ V := sum_nonneg fun j _ => Real.rpow_nonneg (hf j) _
  have hb : 0 ≤ B := (sum_nonneg fun _ _ => sq_nonneg _).trans hB
  have hm : S ^ (q/2) ≤ N ^ (q/2-1) * ∑ i, f (σ i) ^ (q/2) := by
    simpa only [card_univ] using Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg univ
      (f := fun i => f (σ i)) (show 1 ≤ q/2 by linarith) (fun i _ => hf _)
  have hcs : (∑ i, f (σ i) ^ (q/2)) ^ 2 ≤ B * V := by
    rw [sum_by_cells σ (fun j => f j ^ (q/2))]
    apply (sum_mul_sq_le_sq_mul_sq univ (multiplicity σ) (fun j => f j ^ (q/2))).trans
    simp_rw [fun j => square_half (hf j) q]
    exact mul_le_mul_of_nonneg_right hB hv
  have h : S ^ q ≤ N^(q-2) * (B*V) := by
    have hsq := pow_le_pow_left₀ (Real.rpow_nonneg hs _) hm 2
    rw [square_half hs, mul_pow, ← Real.rpow_two, ← Real.rpow_mul hn,
      show (q/2-1)*2 = q-2 by ring] at hsq
    exact hsq.trans (mul_le_mul_of_nonneg_left hcs (Real.rpow_nonneg hn _))
  have hr := Real.rpow_le_rpow (Real.rpow_nonneg hs q) h (show 0 ≤ 1/q by positivity)
  rw [Real.mul_rpow (Real.rpow_nonneg hn _) (mul_nonneg hb hv), Real.mul_rpow hb hv,
    ← Real.rpow_mul hn, show (q-2)*(1/q) = 1-2/q by field_simp,
    ← mul_assoc, one_div, Real.rpow_rpow_inv hs hp.ne'] at hr
  simpa only [one_div] using hr

/-- A partition of the physical window, assigning shared faces to
one cell. The geometric shape is needed only for the local FTC bound. -/
structure Cells (κ : Type*) (K t c : ℝ) where
  cell : κ → Set Point
  measurable : ∀ j, MeasurableSet (cell j)
  disjoint : Pairwise (Disjoint on cell)
  cover : (⋃ j, cell j) = window K t c
  equal : ∀ i j, volume.real (cell i) = volume.real (cell j)

namespace Cells
variable (C : Cells κ K t c)

omit [Fintype κ] in
theorem inside (j : κ) : C.cell j ⊆ window K t c :=
  C.cover ▸ Set.subset_iUnion C.cell j

omit [Fintype κ] [Fintype ι] in
theorem assign (x : ι → Point) (hx : ∀ i, x i ∈ window K t c) :
    ∃ σ : ι → κ, ∀ i, x i ∈ C.cell (σ i) := by
  rw [← C.cover] at hx
  choose σ hσ using fun i => Set.mem_iUnion.mp (hx i)
  exact ⟨σ,hσ⟩

omit [Fintype κ] in
theorem finite (j : κ) : volume (C.cell j) ≠ ⊤ :=
  measure_ne_top_of_subset (C.inside j) (window_finite K t c)

theorem volume_eq (j : κ) :
    volume.real (window K t c) = Fintype.card κ * volume.real (C.cell j) := by
  rw [← C.cover, measureReal_iUnion_fintype C.disjoint C.measurable C.finite]
  simp_rw [fun i => C.equal i j]
  simp

theorem volume_pos (hK : 0 < K) (ht : 0 < t) (hc : 2 ≤ c) (j : κ) :
    0 < volume.real (C.cell j) := by
  have h := window_volume_pos hK ht hc
  rw [C.volume_eq j] at h
  exact pos_of_mul_pos_right h (Nat.cast_nonneg _)

def avg (L : ℝ) (m : Mask) (j : κ) : ℝ :=
  (∫ x in C.cell j, peak K L c m x) / volume.real (C.cell j)

omit [Fintype κ] in
theorem avg_nonneg (L : ℝ) (m : Mask) (j : κ) : 0 ≤ C.avg L m j :=
  div_nonneg (integral_nonneg (peak_nonneg K L c m)) measureReal_nonneg

theorem jensen (hK : 0 < K) (ht : 0 < t) (hc : 2 ≤ c) (hq : 1 ≤ q)
    (L : ℝ) (m : Mask) (j : κ) :
    C.avg L m j ^ q ≤ (∫ x in C.cell j, peak K L c m x ^ q) / volume.real (C.cell j) := by
  have h₀ := (measureReal_ne_zero_iff (C.finite j)).mp (C.volume_pos hK ht hc j).ne'
  have hq' : 0 ≤ q := zero_le_one.trans hq
  have h := (convexOn_rpow hq).map_set_average_le (Real.continuous_rpow_const hq').continuousOn
    isClosed_Ici h₀ (C.finite j) (f := peak K L c m)
    (Filter.Eventually.of_forall fun x => peak_nonneg K L c m x)
    ((integrable_peak K L t c m).mono_set (C.inside j))
    ((integrable_peak_rpow hq' K L t c m).mono_set (C.inside j))
  simpa only [avg, setAverage_eq, smul_eq_mul, div_eq_inv_mul] using h

theorem moment (hK : 0 < K) (ht : 0 < t) (hc : 2 ≤ c) (hq : 1 ≤ q)
    (L : ℝ) (m : Mask) :
    (∑ j, C.avg L m j ^ q) ^ (1/q) ≤ (Fintype.card κ : ℝ) ^ (1/q) * size q K L t c m := by
  have hv := window_volume_pos hK ht hc
  have hf := integrable_peak_rpow (zero_le_one.trans hq) K L t c m
  have hi : 0 ≤ ∫ x in window K t c, peak K L c m x ^ q :=
    integral_nonneg fun x => Real.rpow_nonneg (peak_nonneg K L c m x) q
  rw [size, ← Real.mul_rpow (Nat.cast_nonneg _) (div_nonneg hi hv.le)]
  apply Real.rpow_le_rpow (sum_nonneg fun j _ => Real.rpow_nonneg (C.avg_nonneg L m j) _)
    _ (by have : 0 < q := by linarith
          positivity)
  have he := integral_iUnion_fintype C.measurable C.disjoint (fun j => hf.mono_set (C.inside j))
  rw [C.cover] at he
  rw [he, Finset.sum_div, Finset.mul_sum]
  refine sum_le_sum fun j _ => (C.jensen hK ht hc hq L m j).trans_eq ?_
  have hj := C.volume_pos hK ht hc j
  rw [← mul_div_assoc, div_eq_div_iff hj.ne' hv.ne', C.volume_eq j]
  ring

end Cells

/-- The local mixed-derivative estimate needed from the four applications
of the fundamental theorem of calculus. The cut is fixed on the left.
Its choice may depend on the site. -/
def LocalBound (C : Cells κ K t c) (L A : ℝ) : Prop :=
  ∀ j, ∀ x ∈ C.cell j, ∀ J : Cuts, ‖prefixSum K L 0 (support K L c J) x‖ ≤
    A * ∑ m, C.avg L m j

/-- Hu (II.3.1) before taking the largest of the sixteen norms. -/
theorem sampling_sizes (hK : 0 < K) (ht : 0 < t) (hc : 2 ≤ c) (hq : 2 ≤ q)
    (C : Cells κ K t c) (x : ι → Point) (σ : ι → κ) (hx : ∀ i, x i ∈ C.cell (σ i))
    (hA : 0 ≤ A) (hlocal : LocalBound C L A) (hB : ∑ j, multiplicity σ j ^ 2 ≤ B) :
    ∑ i, peak K L c 0 (x i) ≤ A * (Fintype.card κ : ℝ)^(1/q) *
      (Fintype.card ι : ℝ)^(1-2/q) * B^(1/q) * ∑ m, size q K L t c m := by
  have hb : 0 ≤ B := (sum_nonneg fun _ _ => sq_nonneg _).trans hB
  have hsite (i : ι) : peak K L c 0 (x i) ≤ A * ∑ m, C.avg L m (σ i) := by
    obtain ⟨J,hJ⟩ := peak_attained K L c 0 (x i)
    rw [hJ]
    exact hlocal _ _ (hx i) J
  apply (sum_le_sum (fun i _ => hsite i)).trans
  rw [← Finset.mul_sum, Finset.sum_comm]
  conv_lhs => rw [Finset.mul_sum]
  conv_rhs => rw [Finset.mul_sum]
  refine sum_le_sum fun m _ => ?_
  apply (mul_le_mul_of_nonneg_left (holder_cells hq σ (C.avg L m) (C.avg_nonneg L m) hB)
    hA).trans
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (C.moment hK ht hc (by linarith : 1 ≤ q) L m) (by positivity :
      0 ≤ (Fintype.card ι : ℝ)^(1-2/q) * B^(1/q))) hA).trans_eq
  ring

/-- The sampling factor in (42), with the exact number of cells and arcs.
The arc transformation, cell FTC and pair majorant are separate inputs. -/
theorem sampling (hK : 0 < K) (hL : 0 < L) (ht : 0 < t) (hc : 2 ≤ c) (hq : 2 ≤ q)
    (C : Cells κ K t c) (x : ι → Point) (σ : ι → κ) (hx : ∀ i, x i ∈ C.cell (σ i))
    (hA : 0 ≤ A) (hlocal : LocalBound C L A) (hB : ∑ j, multiplicity σ j ^ 2 ≤ B) :
    ∑ i, peak K L c 0 (x i) ≤ 16*A*Real.sqrt (K*L) * (Fintype.card κ : ℝ)^(1/q) *
      (Fintype.card ι : ℝ)^(1-2/q) * B^(1/q) * norm q K L t c := by
  have hb : 0 ≤ B := (sum_nonneg fun _ _ => sq_nonneg _).trans hB
  apply (sampling_sizes hK ht hc hq C x σ hx hA hlocal hB).trans
  have h := sum_le_sum (s := univ) (fun m _ => size_le hK hL q t c m)
  rw [sum_const, card_univ, card_mask, nsmul_eq_mul] at h
  push_cast at h
  apply (mul_le_mul_of_nonneg_left h (by positivity :
    0 ≤ A * (Fintype.card κ : ℝ)^(1/q) * (Fintype.card ι : ℝ)^(1-2/q) * B^(1/q))).trans_eq
  ring

end GaussCircle.Arc
