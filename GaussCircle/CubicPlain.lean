module

public import GaussCircle.CubicSieveCover

/-! A single unweighted cubic moment for the whole range of Lemma 8.
The interval, moment order and power loss are all fixed. -/
set_option maxHeartbeats 600000
@[expose] public noncomputable section
namespace GaussCircle.Cubic.Fixed
open MeasureTheory Smoothing

def q : ℝ := 93/10
def σ : ℝ := 27/20

theorem q_ge : 2 ≤ q := by norm_num [q]

def plain (j : ℕ) (y : Point) := ∑ k ∈ Finset.range j, wave (k+1) y

def tile (j : ℕ) (z : Point) := Set.Icc z (z + sides j σ)

/-- One estimate for ordinary complete cubic sums. In particular there
is no uniformity requirement in the moment order or in a loss parameter. -/
def Estimate : Prop :=
  ∃ K : ℝ, 1 ≤ K ∧ ∀ j : ℕ, 0 < j → ∀ z : Point,
    (∫ y in tile j z, ‖plain j y‖^q) ≤ K*(j:ℝ)^(10/3:ℝ)

theorem plain_eq (j : ℕ) (y : Point) : plain j y = weyl j (fun _ => 1) y := by
  rw [plain, ← Fin.sum_univ_eq_sum_range]
  simp only [weyl,one_mul]

theorem of_moment (gm : Moment) : Estimate := by
  have hs : σ ≤ 2 := by norm_num [σ]
  obtain ⟨K,hk,h⟩ := gm σ (by norm_num [σ]) hs (1/30) (by norm_num)
  refine ⟨K,hk,?_⟩
  intro j hj z
  have t := local_moment h hj hs (by norm_num [σ,q] : 12-2*σ ≤ q)
    (b := fun _ => 1) (fun _ => by simp) z
  rw [show q-6+1/30 = (10/3:ℝ) by norm_num [q]] at t
  simpa only [tile, plain_eq] using t

theorem continuous_plain (j : ℕ) : Continuous (fun y => ‖plain j y‖^q) := by
  simp only [plain_eq]
  exact continuous_moment _ (by norm_num [q])

theorem integrable_plain (J j : ℕ) (z : Point) :
    IntegrableOn (fun y => ‖plain j y‖^q) (tile J z) :=
  (continuous_plain j).continuousOn.integrableOn_compact isCompact_Icc

theorem prefix_bound {K : ℝ} (hk : 1 ≤ K)
    (est : ∀ j : ℕ, 0 < j → ∀ z : Point,
      (∫ y in tile j z, ‖plain j y‖^q) ≤ K*(j:ℝ)^(10/3:ℝ))
    {j J : ℕ} (hj : j ≤ J) (z : Point) :
    (∫ y in tile J z, ‖plain j y‖^q) ≤ K*(J:ℝ)^(10/3:ℝ) := by
  have kp : 0 < K := by linarith
  rcases Nat.eq_zero_or_pos j with rfl | jp
  · simp only [plain, Finset.range_zero, Finset.sum_empty, norm_zero,
      Real.zero_rpow (by norm_num [q] : q ≠ 0), integral_zero]
    positivity
  have jp' : 0 < (j:ℝ) := by positivity
  have cmp : (J:ℝ)^(-σ) ≤ (j:ℝ)^(-σ) :=
    Real.rpow_le_rpow_of_nonpos jp' (by exact_mod_cast hj) (by norm_num [σ])
  have sub : tile J z ⊆ tile j z := by
    refine Set.Icc_subset_Icc le_rfl (add_le_add le_rfl ?_)
    intro i
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl
    · exact le_rfl
    · exact le_rfl
    · exact cmp
  exact (setIntegral_mono_set (integrable_plain j j z)
    (Filter.Eventually.of_forall fun _ => by positivity) (Filter.Eventually.of_forall sub)).trans
      ((est j jp z).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow jp'.le (by exact_mod_cast hj) (by norm_num)) kp.le))

end GaussCircle.Cubic.Fixed
