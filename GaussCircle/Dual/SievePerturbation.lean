module

public import GaussCircle.Recovery.CommonPrime.Geometric
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-! Moving a bilinear exponential sum off a Fourier grid. A bounded
product perturbation of the phase costs at most exp(2π), by absolute
convergence of the exponential series. -/
set_option maxHeartbeats 1200000
@[expose] public noncomputable section
namespace GaussCircle.Dual.Pair
open Real Finset CommonPrime

variable {α β : Type*} {S : Finset α} {I : Finset β} {W : ℝ}

def BilinearEstimate (S : Finset α) (I : Finset β) (F : α → β → ℝ) (W : ℝ) : Prop :=
  ∀ (a : α → ℂ) (b : β → ℂ), (∀ i ∈ S, ‖a i‖ ≤ 1) → (∀ j ∈ I, ‖b j‖ ≤ 1) →
    ‖∑ i ∈ S, ∑ j ∈ I, a i*b j*osc (F i j)‖ ≤ W

theorem BilinearEstimate.perturb {F : α → β → ℝ} (est : BilinearEstimate S I F W)
    (u : α → ℝ) (v : β → ℝ) (hu : ∀ i ∈ S, |u i| ≤ 1) (hv : ∀ j ∈ I, |v j| ≤ 1) :
    BilinearEstimate S I (fun i j => F i j + u i*v j) (Real.exp (2*π)*W) := by
  intro a b ha hb
  let w := (2:ℂ)*π*Complex.I
  let A := fun (m : ℕ) i => a i * (u i : ℂ)^m
  let B := fun (m : ℕ) j => b j * (v j : ℂ)^m
  let term := fun (i : α) (j : β) (m : ℕ) =>
    (w^m / (m.factorial:ℂ)) * (A m i * B m j * osc (F i j))
  have series (i : α) (j : β) :
      HasSum (term i j) (a i*b j*osc (F i j + u i*v j)) := by
    rw [osc_add, ← mul_assoc]
    have e : osc (u i*v j) = NormedSpace.exp ((u i:ℂ)*(v j:ℂ)*w) := by
      rw [osc,Complex.ofReal_mul,Complex.exp_eq_exp_ℂ]
    rw [e]
    have s := (NormedSpace.expSeries_div_hasSum_exp ((u i:ℂ)*(v j:ℂ)*w)).mul_left
      (a i*b j*osc (F i j))
    apply s.congr_fun
    intro m
    dsimp only [term,A,B]
    rw [mul_pow,mul_pow]
    ring
  have s : HasSum (fun m => ∑ i ∈ S, ∑ j ∈ I, term i j m)
      (∑ i ∈ S, ∑ j ∈ I, a i*b j*osc (F i j + u i*v j)) :=
    hasSum_sum (f := fun i m => ∑ j ∈ I, term i j m) fun i _ =>
      hasSum_sum (f := term i) fun j _ => series i j
  rw [Real.exp_eq_exp_ℝ]
  apply s.norm_le_of_bounded ((NormedSpace.expSeries_div_hasSum_exp (2*π)).mul_right W)
  intro m
  have a' (i : α) (hi : i ∈ S) : ‖A m i‖ ≤ 1 := by
    unfold A
    rw [norm_mul,norm_pow,
      Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (by positivity) (ha i hi)).trans (pow_le_one₀ (abs_nonneg _) (hu i hi))
  have b' (j : β) (hj : j ∈ I) : ‖B m j‖ ≤ 1 := by
    unfold B
    rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (by positivity) (hb j hj)).trans (pow_le_one₀ (abs_nonneg _) (hv j hj))
  have hw : ‖w‖ = 2*π := by
    unfold w
    rw [norm_mul,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
    norm_num
  simp only [term,← mul_sum,norm_mul,norm_div,norm_pow,hw,Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left (est (A m) (B m) a' b') (by positivity)

end GaussCircle.Dual.Pair
