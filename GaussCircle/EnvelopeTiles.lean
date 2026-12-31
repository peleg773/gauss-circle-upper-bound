module

public import GaussCircle.Descent
public import GaussCircle.EnvelopeIntegral
public import Mathlib.MeasureTheory.Function.L2Space

/-! §5.2, the two Cauchy–Schwarz arguments before reassembly.
Each tile is a measure space including the incident children and
the static modes with their weights. Each F is already divided by
√Mⱼ. All tile inequalities below are prior to summing over tiles. -/
@[expose] public noncomputable section
open MeasureTheory
namespace GaussCircle.Envelope

variable {α ι κ : Type*} [MeasurableSpace α] [Fintype ι] [Fintype κ]
variable {μ : Measure α} {m : Moments ι} {W s τ η r : ℝ} {j q : ℕ}

/-- Split the q/2-th power into the powers a and b on a single
tile. We use a = 0 or 1. -/
theorem cauchy {f : α → ℂ} {a b : ℕ}
    (hf : AEStronglyMeasurable f μ)
    (ha : Integrable (fun x => ‖f x‖ ^ (a*2)) μ)
    (hb : Integrable (fun x => ‖f x‖ ^ (b*2)) μ) :
    (moment μ f (a+b)) ^ 2 ≤ moment μ f (a*2) * moment μ f (b*2) := by
  have mem (k : ℕ) (hk : Integrable (fun x => ‖f x‖ ^ (k*2)) μ) :
      MemLp (fun x => ‖f x‖ ^ k) (ENNReal.ofReal 2) μ := by
    rw [show ENNReal.ofReal 2 = 2 by norm_num]
    apply (memLp_two_iff_integrable_sq (hf.norm.pow k)).mpr
    simpa only [pow_mul, Pi.pow_apply] using hk
  have hn (k : ℕ) : 0 ≤ᵐ[μ] fun x => ‖f x‖ ^ k :=
    Filter.Eventually.of_forall fun _ => pow_nonneg (norm_nonneg _) k
  have hc : Real.HolderConjugate 2 2 := by rw [Real.holderConjugate_iff]; norm_num
  have hh := integral_mul_le_Lp_mul_Lq_of_nonneg hc (hn a) (hn b) (mem a ha) (mem b hb)
  have h₁ : moment μ f (a+b) ≤
      (moment μ f (a*2)) ^ (1/2 : ℝ) * (moment μ f (b*2)) ^ (1/2 : ℝ) := by
    simpa only [moment, pow_add, pow_mul, Real.rpow_two] using hh
  refine (pow_le_pow_left₀ (moment_nonneg μ f _) h₁ 2).trans_eq ?_
  rw [mul_pow, ← Real.rpow_mul_natCast (moment_nonneg μ f _),
    ← Real.rpow_mul_natCast (moment_nonneg μ f _)]
  norm_num

/-- κ indexes the tiles of a single dyad (over all sectors and
cells). The map 'cap' records the child index on each component. -/
structure Tiles (α ι κ : Type*) [MeasurableSpace α] where
  vol : Weights κ
  weight : κ → Measure α
  cap : κ → α → ι
  F : κ → α → ℂ
  meas : ∀ u, AEStronglyMeasurable (F u) (weight u)
  finite : ∀ u, ∀ n : ℕ, n ≤ 10 → Integrable (fun z => ‖F u z‖ ^ n) (weight u)

def Tiles.energy (D : Tiles α ι κ) (p : ℕ) :=
  D.vol.avg (fun u => (moment (D.weight u) (D.F u) p) ^ 2)

def Tiles.weighted (D : Tiles α ι κ) (n : ℕ) (w : ι → ℝ) (u : κ) (z : α) :=
  w (D.cap u z) * ‖D.F u z‖ ^ n

/-- The tile mass and local second moment each include O(k) children.
The second bound uses the neighboring maximum of §5.2, independently
of which child occurs in the second factor. The last two fields are
the linear reassembly input (9) with a fixed child multiplier. -/
structure Localized (D : Tiles α ι κ) (m : Moments ι) (j : ℕ) (N : ι → ℝ)
    (W η r : ℝ) : Prop where
  mass : ∀ u, moment (D.weight u) (D.F u) 0 ≤ W ^ (r + η/4)
  second : ∀ u, ∀ᵐ z ∂(D.weight u), moment (D.weight u) (D.F u) 2 ≤
    W ^ (r + η/4) * N (D.cap u z)
  integrable : ∀ n, Order n → ∀ w : ι → ℝ, (∀ i, 0 ≤ w i) →
    ∀ u, Integrable (D.weighted n w u) (D.weight u)
  reassembly : ∀ n, Order n → ∀ w : ι → ℝ, (∀ i, 0 ≤ w i) →
    D.vol.avg (fun u => ∫ z, D.weighted n w u z ∂(D.weight u)) ≤
      W ^ (η/4) * (m.grid j).avg (fun i => w i * m.Z j n i)

namespace Localized

variable {D : Tiles α ι κ} {N : ι → ℝ} (L : Localized D m j N W η r)
include L

theorem estimate (hW : 0 < W) {a b : ℕ} (ha : a ≤ 1) (hb : Order (b*2))
    {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (localBound : ∀ u, ∀ᵐ z ∂(D.weight u), moment (D.weight u) (D.F u) (a*2) ≤
      W ^ (r + η/4) * w (D.cap u z)) :
    D.energy (a+b) ≤ W ^ (r + η/2) * (m.grid j).avg (fun i => w i * m.Z j (b*2) i) := by
  have hp := Real.rpow_nonneg hW.le (r + η/4)
  calc
    _ ≤ D.vol.avg (fun u => W ^ (r + η/4) * ∫ z, D.weighted (b*2) w u z ∂(D.weight u)) := by
      apply Weights.mono
      intro u
      refine (cauchy (D.meas u) (D.finite u (a*2) (by omega)) (D.finite u (b*2) hb.2.1)).trans ?_
      unfold moment
      rw [← integral_const_mul, ← integral_const_mul]
      apply integral_mono_ae ((D.finite u _ hb.2.1).const_mul _)
        ((L.integrable _ hb w hw u).const_mul _)
      filter_upwards [localBound u] with z hz
      unfold Tiles.weighted
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hz (pow_nonneg (norm_nonneg _) _)
    _ ≤ W ^ (r + η/4) * (W ^ (η/4) * (m.grid j).avg (fun i => w i * m.Z j (b*2) i)) := by
      rw [Weights.scale]
      exact mul_le_mul_of_nonneg_left (L.reassembly _ hb w hw) hp
    _ = _ := by rw [← mul_assoc, ← Real.rpow_add hW]; congr 2; ring

/-- The small scales retain the full order. -/
theorem small (hW : 0 < W) {p : ℕ} (hp : Order (p*2)) :
    D.energy p ≤ W ^ (r + η/2) * m.total j (p*2) := by
  have hm (u : κ) : ∀ᵐ z ∂(D.weight u), moment (D.weight u) (D.F u) (0*2) ≤
      W ^ (r + η/4) * (fun _ : ι => (1:ℝ)) (D.cap u z) :=
    Filter.Eventually.of_forall fun _ => by simpa using L.mass u
  simpa only [Nat.zero_add, one_mul, Moments.total] using
    L.estimate hW (a := 0) (by decide) hp (w := fun _ => 1) (fun _ => zero_le_one) hm

/-- The large scales lower the order by two and introduce N. -/
theorem large (hW : 0 < W) {p : ℕ} (hp : Order (p*2)) (hN : ∀ i, 0 ≤ N i) :
    D.energy (p+1) ≤ W ^ (r + η/2) * (m.grid j).avg (fun i => N i * m.Z j (p*2) i) := by
  rw [Nat.add_comm p 1]
  exact L.estimate hW (a := 1) (by decide) hp hN L.second

end Localized
end GaussCircle.Envelope
