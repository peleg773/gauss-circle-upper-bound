module

public import GaussCircle.Dual.Middle
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Verify the derivative hypotheses in [HB] and [TY] at σ = 1/2
for every order, including the linear perturbation in the first derivative. -/
set_option maxHeartbeats 800000
@[expose] public noncomputable section
namespace GaussCircle.Dual
open Real Finset
open scoped ContDiff Topology

/-- The smooth phases from the exponent-pair definition with σ = 1/2.
Requiring all orders suffices for either of the two citations. -/
def CloseToPower (f : ℝ → ℝ) (N y c : ℝ) : Prop :=
  ContDiffOn ℝ ∞ f (Set.Ioi 0) ∧ ∀ n : ℕ, ∀ x ∈ Set.Icc N (2*N),
    |iteratedDeriv (n+1) f x - iteratedDeriv n (fun z => y / √z) x| ≤
      c * |iteratedDeriv n (fun z => y / √z) x|

/-- The cited exponent-pair assertion restricted to the smooth
positive-ray phases above. Allow an ε loss on both powers, as in [TY].
The interval of summation is clipped within (N,2N]. -/
def ExponentPair (κ ℓ : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ c A : ℝ, 0 < c ∧ 0 < A ∧
    ∀ (N y : ℝ) (f : ℝ → ℝ), 1 ≤ N → √N ≤ y → CloseToPower f N y c →
      ∀ l u : ℕ, (∀ q ∈ Ico l u, N < (q:ℝ) ∧ (q:ℝ) ≤ 2*N) →
        ‖∑ q ∈ Ico l u, e (f q)‖ ≤ A*(y/√N)^(κ+η)*N^(ℓ+η)

def shifted (X w₀ x : ℝ) := √X * √x - w₀*x

theorem close_shifted {X w₀ N c : ℝ} (hN : 0 < N) (hc : 0 < c)
    (hw₀ : |w₀| ≤ 1/4) (hscale : 1/4 ≤ c*(√X/2 / √(2*N))) :
    CloseToPower (shifted X w₀) N (√X/2) c := by
  refine ⟨(contDiffOn_const.mul (contDiffOn_id.sqrt ?_)).sub
    (contDiffOn_const.mul contDiffOn_id),?_⟩
  · exact fun x hx => (show 0 < x from hx).ne'
  intro n x hx
  have hp := hN.trans_le hx.1
  let g := fun z : ℝ => √X/2 / √z
  have hd : deriv (shifted X w₀) =ᶠ[𝓝 x] (fun z => -w₀ + g z) := by
    filter_upwards [lt_mem_nhds hp] with z hz
    have hf := ((Real.hasDerivAt_sqrt hz.ne').const_mul (√X)).sub
      ((hasDerivAt_id' z).const_mul w₀)
    unfold shifted g
    exact hf.deriv.trans (by ring)
  rw [iteratedDeriv_succ',hd.iteratedDeriv_eq n]
  cases n with
  | zero =>
    simp only [iteratedDeriv_zero, g, add_sub_cancel_right, abs_neg]
    exact hw₀.trans (hscale.trans (mul_le_mul_of_nonneg_left
      ((div_le_div_of_nonneg_left (by positivity) (by positivity)
        (Real.sqrt_le_sqrt hx.2)).trans (le_abs_self _)) hc.le))
  | succ n =>
    rw [iteratedDeriv_const_add (Nat.succ_pos n)]
    simp only [g,sub_self,abs_zero]
    positivity

end GaussCircle.Dual
