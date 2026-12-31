module

public import GaussCircle.Disk
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Tactic.FinCases

/-! The normalized maximal prefix norms Dq of §7.1 and Hu §II.3.
The interval cuts are made before maximizing at each physical point.
The third coordinate stays on a positive band. -/
@[expose] public noncomputable section
namespace GaussCircle.Arc
open MeasureTheory

abbrev Point := Fin 4 → ℝ
abbrev Mask := Fin 4 → Fin 2

theorem card_mask : Fintype.card Mask = 16 := by
  simp [Mask]

def frequency (a : ℤ × ℤ) : Point :=
  let k : ℝ := a.1
  let l : ℝ := a.2
  ![k*l, l, l*Real.sqrt k, l/Real.sqrt k]

def scale (K L : ℝ) : Point := ![K*L, L, L*Real.sqrt K, L/Real.sqrt K]

def coeff (K L : ℝ) (m : Mask) (a : ℤ × ℤ) : ℝ :=
  ∏ i, (frequency a i / scale K L i) ^ (m i).val

@[simp] theorem coeff_zero (K L : ℝ) (a : ℤ × ℤ) : coeff K L 0 a = 1 := by
  simp [coeff]

def rectangle (K L c : ℝ) : Finset (ℤ × ℤ) :=
  (Finset.Icc ⌈K/c⌉ ⌊c*K⌋) ×ˢ (Finset.Icc ⌈L/c⌉ ⌊c*L⌋)

/-- Open, closed, half-open, unbounded and empty intervals are allowed. -/
abbrev Interval := {J : Set ℝ // J.OrdConnected}
abbrev Cuts := Interval × Interval × Interval

def full : Cuts :=
  let J : Interval := ⟨Set.univ, Set.ordConnected_univ⟩
  (J,J,J)

open scoped Classical in
def support (K L c : ℝ) (J : Cuts) : Finset (ℤ × ℤ) :=
  (rectangle K L c).filter fun a =>
    (a.1 : ℝ) ∈ J.1.val ∧ (a.2 : ℝ) ∈ J.2.1.val ∧ frequency a 3 ∈ J.2.2.val

theorem mem_support {K L c : ℝ} {J : Cuts} {a : ℤ × ℤ} :
    a ∈ support K L c J ↔
      ((K/c ≤ (a.1 : ℝ) ∧ (a.1 : ℝ) ≤ c*K) ∧
       (L/c ≤ (a.2 : ℝ) ∧ (a.2 : ℝ) ≤ c*L)) ∧
      (a.1 : ℝ) ∈ J.1.val ∧ (a.2 : ℝ) ∈ J.2.1.val ∧
      (a.2 : ℝ)/Real.sqrt a.1 ∈ J.2.2.val := by
  classical
  rw [support, Finset.mem_filter]
  simp only [rectangle, Finset.mem_product, Finset.mem_Icc, Int.ceil_le, Int.le_floor]
  rfl

theorem finite_supports (K L c : ℝ) : (Set.range (support K L c)).Finite := by
  classical
  apply (rectangle K L c).powerset.finite_toSet.subset
  rintro _ ⟨J,rfl⟩
  exact Finset.mem_powerset.mpr (Finset.filter_subset _ _)

def supports (K L c : ℝ) := (finite_supports K L c).toFinset

theorem mem_supports {K L c : ℝ} {S : Finset (ℤ × ℤ)} :
    S ∈ supports K L c ↔ ∃ J, support K L c J = S :=
  Set.Finite.mem_toFinset _

theorem supports_nonempty (K L c : ℝ) : (supports K L c).Nonempty :=
  ⟨_, mem_supports.mpr ⟨full, rfl⟩⟩

def prefixSum (K L : ℝ) (m : Mask) (S : Finset (ℤ × ℤ)) (x : Point) : ℂ :=
  ∑ a ∈ S, (coeff K L m a : ℂ) * e (∑ i, x i * frequency a i)

/-- Hu's F* with mask m, without the √(KL) divisor. -/
def peak (K L c : ℝ) (m : Mask) (x : Point) : ℝ :=
  (supports K L c).sup' (supports_nonempty K L c) fun S => ‖prefixSum K L m S x‖

theorem prefix_le_peak (K L c : ℝ) (m : Mask) (J : Cuts) (x : Point) :
    ‖prefixSum K L m (support K L c J) x‖ ≤ peak K L c m x :=
  Finset.le_sup' (fun S => ‖prefixSum K L m S x‖) (mem_supports.mpr ⟨J,rfl⟩)

theorem peak_attained (K L c : ℝ) (m : Mask) (x : Point) :
    ∃ J, peak K L c m x = ‖prefixSum K L m (support K L c J) x‖ := by
  obtain ⟨S,hS,h⟩ := Finset.exists_mem_eq_sup' (supports_nonempty K L c)
    (fun S => ‖prefixSum K L m S x‖)
  obtain ⟨J,rfl⟩ := mem_supports.mp hS
  exact ⟨J,h⟩

theorem peak_nonneg (K L c : ℝ) (m : Mask) (x : Point) : 0 ≤ peak K L c m x :=
  (_root_.norm_nonneg _).trans (prefix_le_peak K L c m full x)

theorem continuous_peak (K L c : ℝ) (m : Mask) : Continuous (peak K L c m) := by
  refine Continuous.finset_sup'_apply (f := fun S x => ‖prefixSum K L m S x‖)
    (supports_nonempty K L c) ?_
  intro S _
  unfold prefixSum e
  fun_prop

def height (K t : ℝ) := t ^ (-2 : ℤ) * Real.sqrt K

def lower (K t c : ℝ) : Point := ![0, 0, height K t/c, -(c*height K t)]
def upper (K t c : ℝ) : Point := ![1, 1, c*height K t, c*height K t]

def window (K t c : ℝ) : Set Point := Set.Icc (lower K t c) (upper K t c)

theorem window_compact (K t c : ℝ) : IsCompact (window K t c) := isCompact_Icc

theorem window_finite (K t c : ℝ) : volume (window K t c) ≠ ⊤ :=
  (window_compact K t c).measure_ne_top

variable {K t c : ℝ}

theorem height_pos (hK : 0 < K) (ht : 0 < t) : 0 < height K t := by
  unfold height
  positivity

theorem band_pos (hK : 0 < K) (ht : 0 < t) (hc : 2 ≤ c) {x : Point}
    (hx : x ∈ window K t c) : 0 < x 2 :=
  lt_of_lt_of_le (div_pos (height_pos hK ht) (by linarith : 0 < c)) (hx.1 2)

theorem window_volume (hK : 0 < K) (ht : 0 < t) (hc : 2 ≤ c) :
    volume.real (window K t c) = 2*(c^2-1)*(height K t)^2 := by
  have hh := height_pos hK ht
  have hc' : 0 < c := by linarith
  have ha : height K t / c ≤ c * height K t := by
    apply (div_le_self hh.le (show 1 ≤ c by linarith)).trans
    exact le_mul_of_one_le_left hh.le (by linarith)
  have hb : -(c * height K t) ≤ c * height K t := neg_le_self (by positivity)
  have hl : lower K t c ≤ upper K t c := by
    intro i
    fin_cases i <;> simp [lower, upper, ha, hb]
  rw [window, measureReal_def, Real.volume_Icc_pi_toReal hl]
  simp [Fin.prod_univ_succ, lower, upper]
  field_simp
  ring

theorem window_volume_pos (hK : 0 < K) (ht : 0 < t) (hc : 2 ≤ c) :
    0 < volume.real (window K t c) := by
  rw [window_volume hK ht hc]
  have := height_pos hK ht
  have : 0 < c^2 - 1 := by nlinarith
  positivity

theorem integrable_peak (K L t c : ℝ) (m : Mask) :
    IntegrableOn (peak K L c m) (window K t c) :=
  (continuous_peak K L c m).continuousOn.integrableOn_compact (window_compact K t c)

theorem integrable_peak_rpow {q : ℝ} (hq : 0 ≤ q) (K L t c : ℝ) (m : Mask) :
    IntegrableOn (fun x => peak K L c m x ^ q) (window K t c) :=
  ((continuous_peak K L c m).rpow_const fun _ => Or.inr hq).continuousOn.integrableOn_compact
    (window_compact K t c)

/-- Probability Lq size on the window for one mask. -/
def size (q K L t c : ℝ) (m : Mask) : ℝ :=
  ((∫ x in window K t c, peak K L c m x ^ q) / volume.real (window K t c)) ^ (1/q)

theorem size_nonneg (q K L t c : ℝ) (m : Mask) : 0 ≤ size q K L t c m :=
  Real.rpow_nonneg (div_nonneg
    (integral_nonneg fun x => Real.rpow_nonneg (peak_nonneg K L c m x) q)
    measureReal_nonneg) _

/-- Dq as on p. 23, with the square-root normalization. -/
def norm (q K L t c : ℝ) : ℝ :=
  (Finset.univ.sup' Finset.univ_nonempty (size q K L t c)) / Real.sqrt (K*L)

theorem norm_nonneg (q K L t c : ℝ) : 0 ≤ norm q K L t c :=
  div_nonneg ((size_nonneg q K L t c 0).trans
    (Finset.le_sup' _ (Finset.mem_univ _))) (Real.sqrt_nonneg _)

theorem norm_attained (q K L t c : ℝ) :
    ∃ m, norm q K L t c = size q K L t c m / Real.sqrt (K*L) := by
  obtain ⟨m,_,hm⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (size q K L t c)
  exact ⟨m, congrArg (· / Real.sqrt (K*L)) hm⟩

theorem size_le {K L : ℝ} (hK : 0 < K) (hL : 0 < L) (q t c : ℝ) (m : Mask) :
    size q K L t c m ≤ Real.sqrt (K*L)*norm q K L t c := by
  rw [norm, mul_div_cancel₀ _ (Real.sqrt_pos.mpr (mul_pos hK hL)).ne']
  exact Finset.le_sup' _ (Finset.mem_univ _)

end GaussCircle.Arc
