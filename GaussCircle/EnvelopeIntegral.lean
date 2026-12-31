module

public import GaussCircle.Envelope
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Supremum interpolation for the actual averages in §§2 and 4.
The input f at level three is S / √M₃. -/
@[expose] public noncomputable section
open MeasureTheory
namespace GaussCircle.Envelope

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {W s τ η A : ℝ}

def moment (μ : Measure α) (f : α → ℂ) (q : ℕ) := ∫ x, ‖f x‖ ^ q ∂μ

theorem moment_nonneg (μ : Measure α) (f : α → ℂ) (q : ℕ) :
    0 ≤ moment μ f q := integral_nonneg fun _ => pow_nonneg (norm_nonneg _) _

/-- Applies both to a single discarded ray (n = 2) and to
a retained terminal cap (n = 4). -/
theorem moment_le {f : α → ℂ} {B : ℝ} {q n : ℕ} (hn : n ≤ q)
    (hf : AEStronglyMeasurable f μ) (hi : Integrable (fun x => ‖f x‖ ^ n) μ)
    (hs : ∀ᵐ x ∂μ, ‖f x‖ ≤ B) :
    Integrable (fun x => ‖f x‖ ^ q) μ ∧ moment μ f q ≤ B ^ (q-n) * moment μ f n := by
  have hle : ∀ᵐ x ∂μ, ‖f x‖ ^ q ≤ B ^ (q-n) * ‖f x‖ ^ n := by
    filter_upwards [hs] with x hx
    calc
      _ = ‖f x‖ ^ (q-n) * ‖f x‖ ^ n := by rw [← pow_add, Nat.sub_add_cancel hn]
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hx _)
        (pow_nonneg (norm_nonneg _) _)
  have hg := hi.const_mul (B ^ (q-n))
  have hq := hg.mono_nonneg (hf.norm.pow q)
    (Filter.Eventually.of_forall fun x => pow_nonneg (norm_nonneg _) q) hle
  refine ⟨hq, ?_⟩
  unfold moment
  rw [← integral_const_mul]
  exact integral_mono_ae hq hg hle

/-- Obtain the per-symbol higher moments from Lemma 4 and the cap
supremum. Reserve half the loss for the fourth moment and at most
six copies of η/12 for the supremum. -/
theorem cap_moment (h : Scale W s τ η) {q : ℕ} (hq : Order q)
    {f : α → ℂ} (hf : AEStronglyMeasurable f μ) (hi : Integrable (fun x => ‖f x‖ ^ 4) μ)
    (hA : 0 ≤ A) (hs : ∀ᵐ x ∂μ, ‖f x‖ ≤ W ^ (s/2 + η/12) * A)
    (h₄ : moment μ f 4 ≤ W ^ (max (2 - 4*s) 0 + τ + η/2)) :
    moment μ f q ≤ W ^ (power s q + τ + η) * A ^ ((q:ℝ)-4) := by
  refine (moment_le hq.1 hf hi hs).2.trans ?_
  have hp := Real.rpow_nonneg h.pos.le (s/2 + η/12)
  refine (mul_le_mul_of_nonneg_left h₄ (pow_nonneg (mul_nonneg hp hA) (q-4))).trans ?_
  rw [mul_pow, mul_right_comm, ← Real.rpow_mul_natCast h.pos.le, ← Real.rpow_add h.pos,
    ← Real.rpow_natCast A, Nat.cast_sub hq.1, Nat.cast_ofNat]
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hA _)
  apply Real.rpow_le_rpow_of_exponent_le h.base
  have h₁₀ : (q:ℝ) ≤ 10 := by exact_mod_cast hq.2.1
  unfold power
  nlinarith [mul_nonneg (sub_nonneg.mpr h₁₀) h.loss]

variable {ι : Type*} [Fintype ι] {m : Moments ι}

/-- Normalized retained functions on the enlarged level-three
window. One family per cap is used simultaneously for all orders.
The family can include the zero symbol on empty padded caps. -/
structure Caps (μ : Measure α) (m : Moments ι) (W s τ η : ℝ) where
  family : ι → Set (α → ℂ)
  nonempty : ∀ i, (family i).Nonempty
  measure : ∀ i, ∀ f ∈ family i, AEStronglyMeasurable f μ
  finite : ∀ i, ∀ f ∈ family i, Integrable (fun x => ‖f x‖ ^ 4) μ
  supremum : ∀ q, Order q → ∀ i, m.Z 3 q i = sSup ((fun f => moment μ f q) '' family i)
  fourth : ∀ i, ∀ f ∈ family i, moment μ f 4 ≤ W ^ (max (2 - 4*s) 0 + τ + η/2)
  A : ι → ℝ
  one : ∀ i, 1 ≤ A i
  point : ∀ i, ∀ f ∈ family i, ∀ᵐ x ∂μ, ‖f x‖ ≤ W ^ (s/2 + η/12) * A i
  sixth : (m.grid 3).avg (fun i => A i ^ 6) ≤ W ^ (2*τ + η)
  farey : 1/2 < s → ∀ i, A i ≤ W ^ (1/3 - s/2)
  row : ι → Weights ι
  mass : ∀ i, ∑ k, (row i).wt k = 1
  column : ∀ k, (m.grid 2).avg (fun i => (row i).wt k) ≤ (m.grid 3).wt k
  square : ∀ q, Order q → q ≤ 8 → ∀ i, m.Z 2 q i ≤
    W ^ η * ((row i).avg fun k => m.Z 3 q k ^ (2/(q:ℝ))) ^ ((q:ℝ)/2)

/-- The supremum is taken only after applying the per-symbol
estimate to the entire cap, without splitting the retained rays. -/
def Caps.terminal (C : Caps μ m W s τ η) (h : Scale W s τ η) :
    Terminal m W s τ η where
  A := C.A
  one := C.one
  sixth := C.sixth
  farey := C.farey
  row := C.row
  mass := C.mass
  column := C.column
  square := C.square
  fourth := by
    intro q hq i
    rw [C.supremum q hq i]
    refine csSup_le ((C.nonempty i).image _) ?_
    rintro _ ⟨f,hf,rfl⟩
    exact cap_moment h hq (C.measure i f hf) (C.finite i f hf) (zero_le_one.trans (C.one i))
      (C.point i f hf) (C.fourth i f hf)

end GaussCircle.Envelope
