module

public import GaussCircle.SeparationSum
public import GaussCircle.ConvolutionBox

/-! The square function of (37) and its exact ordered-pair expansion.
A Whitney assignment labels each off-diagonal ordered pair by one scale.
Only the number of pairs with a given label enters (38). -/
@[expose] public noncomputable section
open MeasureTheory Finset
open scoped ComplexConjugate
namespace GaussCircle.Sieve.Separation

variable {J n : ℕ} {D Δ K s : ℝ}

/-- A ν is represented by its set of caps θ. Each cap is the finite
set of indices k with (k+1)/J in the cap. -/
abbrev Caps (J : ℕ) := Finset (Finset (Fin J))

def squareFunction (b : Fin J → ℂ) (S : Caps J) (y : Point) :=
  ∑ θ ∈ S, ‖∑ k ∈ θ, b k * wave (k.val+1) y‖^2

/-- The label none is reserved for the diagonal. -/
def grouped {E : Type*} [AddCommMonoid E] (S : Caps J)
    (tag : Fin J → Fin J → Option (Fin n)) (i : Option (Fin n))
    (F : Fin J → Fin J → E) :=
  ∑ θ ∈ S, ∑ k ∈ θ, ∑ l ∈ θ, if tag k l = i then F k l else 0

def pairMass (S : Caps J) (tag : Fin J → Fin J → Option (Fin n)) (i : Option (Fin n)) :=
  grouped S tag i (fun _ _ => (1:ℝ))

def pairSum (b : Fin J → ℂ) (S : Caps J) (tag : Fin J → Fin J → Option (Fin n))
    (i : Option (Fin n)) (y : Point) :=
  grouped S tag i (fun k l => (b k * wave (k.val+1) y) * conj (b l * wave (l.val+1) y))

/-- Every pair occurs exactly once, regardless of how the labels were chosen. -/
theorem square_expansion (b : Fin J → ℂ) (S : Caps J)
    (tag : Fin J → Fin J → Option (Fin n)) (y : Point) :
    (squareFunction b S y : ℂ) = ∑ i, pairSum b S tag i y := by
  unfold squareFunction pairSum grouped
  rw [Complex.ofReal_sum, sum_comm]
  apply sum_congr rfl
  intro θ _
  rw [Complex.sq_norm, ← Complex.mul_conj, map_sum, sum_mul, sum_comm]
  apply sum_congr rfl
  intro k _
  rw [mul_sum, sum_comm]
  apply sum_congr rfl
  intro l _
  simp

theorem pairSum_continuous (b : Fin J → ℂ) (S : Caps J)
    (tag : Fin J → Fin J → Option (Fin n)) (i : Option (Fin n)) :
    Continuous (pairSum b S tag i) := by
  unfold pairSum grouped
  refine continuous_finsetSum _ fun θ _ => continuous_finsetSum _ fun k _ =>
    continuous_finsetSum _ fun l _ => ?_
  by_cases h : tag k l = i
  · simp only [h, ↓reduceIte]
    exact (continuous_const.mul (continuous_wave _)).mul
      (continuous_const.mul (continuous_wave _)).star
  · simp only [h, ↓reduceIte]
    exact continuous_const

/-- In particular, a bound K J² r s for the number of ordered
pairs gives (38) before any analytic estimates are applied. -/
theorem norm_pairSum_le {b : Fin J → ℂ} (hb : ∀ k, ‖b k‖ ≤ 1) (S : Caps J)
    (tag : Fin J → Fin J → Option (Fin n)) (i : Option (Fin n)) (y : Point) :
    ‖pairSum b S tag i y‖ ≤ pairMass S tag i := by
  unfold pairSum pairMass grouped
  refine (norm_sum_le _ _).trans (sum_le_sum fun θ _ =>
    (norm_sum_le _ _).trans (sum_le_sum fun k _ =>
    (norm_sum_le _ _).trans (sum_le_sum fun l _ => ?_)))
  split
  · rw [norm_mul, Complex.norm_conj, norm_mul, norm_mul, norm_wave, norm_wave, mul_one, mul_one]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hb l)).trans (hb k)
  · simp

theorem pairMass_diagonal (S : Caps J) (tag : Fin J → Fin J → Option (Fin n))
    (hd : ∀ θ ∈ S, ∀ k ∈ θ, ∀ l ∈ θ, tag k l = none ↔ k = l) :
    pairMass S tag none = ∑ θ ∈ S, (θ.card : ℝ) := by
  unfold pairMass grouped
  refine sum_congr rfl fun θ hθ => ?_
  calc
    _ = ∑ _ ∈ θ, (1:ℝ) := by
      refine sum_congr rfl fun k hk => ?_
      have he : (∑ l ∈ θ, if tag k l = none then (1:ℝ) else 0) =
          ∑ l ∈ θ, if k = l then (1:ℝ) else 0 :=
        sum_congr rfl fun l hl => by simp only [hd θ hθ k hk l hl]
      rw [he]
      simp [hk]
    _ = _ := by simp

/-- Purely combinatorial data for one block of (37). A single scale
must account for at most K J² r s ordered pairs. -/
structure Assignment (J : ℕ) (Δ K s : ℝ) where
  caps : Caps J
  n : ℕ
  tag : Fin J → Fin J → Option (Fin n)
  r : Fin n → ℝ
  diagonal : ∀ θ ∈ caps, ∀ k ∈ θ, ∀ l ∈ θ, tag k l = none ↔ k = l
  indices : (∑ θ ∈ caps, (θ.card : ℝ)) ≤ K*J*s
  count : (n:ℝ)+1 ≤ K
  pos : ∀ i, 0 < r i
  small : ∀ i, r i ≤ s
  cap : ∀ i, r i ≤ K * widthA Δ
  pairs : ∀ i, pairMass caps tag (some i) ≤ K*(J:ℝ)^2*r i*s

def Assignment.piece (a : Assignment J Δ K s) (b : Fin J → ℂ) (i : Fin a.n) (y : Point) :=
  ‖pairSum b a.caps a.tag (some i) y‖

/-- The triangle inequality after the ordered-pair expansion. -/
theorem Assignment.majorize (a : Assignment J Δ K s) {b : Fin J → ℂ}
    (hb : ∀ k, ‖b k‖ ≤ 1) (y : Point) :
    squareFunction b a.caps y ≤ K*J*s + ∑ i, a.piece b i y := by
  have hp : 0 ≤ squareFunction b a.caps y := sum_nonneg fun _ _ => sq_nonneg _
  have hd := norm_pairSum_le hb a.caps a.tag none y
  rw [pairMass_diagonal _ _ a.diagonal] at hd
  calc
    _ = ‖(squareFunction b a.caps y : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg hp]
    _ ≤ _ := by
      rw [square_expansion b a.caps a.tag y, Fintype.sum_option]
      exact (norm_add_le _ _).trans (add_le_add (hd.trans a.indices) (norm_sum_le _ _))

/-- The only analytic estimates on a particular Whitney assignment. -/
def Assignment.Estimates (a : Assignment J Δ K s) (μ : Measure Point) (D : ℝ)
    (b : Fin J → ℂ) : Prop :=
  ∀ i, let r := a.r i
       TwoTails μ (a.piece b i) (K*((J:ℝ)*r)^15*(s/r)^(15/2 : ℝ))
         (K*((J:ℝ)*r)^5*(s/r)^5/D) ∨
       ((J:ℝ)*r ≤ K * D^(-(1/4 : ℝ)) ∧
         (∫ x, a.piece b i x ^ 11 ∂μ) ≤ K * (s/r)^(11/2 : ℝ) * ((J:ℝ)*r)^12)

/-- Construct the block needed by the level-set summation from the
actual Weyl square function and the analytic input on each Gᵣ. -/
theorem Assignment.block (a : Assignment J Δ K s) {b : Fin J → ℂ}
    (hb : ∀ k, ‖b k‖ ≤ 1) {μ : Measure Point} (he : a.Estimates μ D b) :
    Block μ J D Δ K s (squareFunction b a.caps) := by
  have hc : Continuous (squareFunction b a.caps) :=
    continuous_finsetSum _ fun θ _ => (continuous_finsetSum _ fun k _ =>
      continuous_const.mul (continuous_wave (k.val+1))).norm.pow 2
  refine ⟨hc.measurable, fun _ => sum_nonneg fun _ _ => sq_nonneg _, a.n, a.piece b,
    a.count, fun i => ?_, a.majorize hb⟩
  exact ⟨(pairSum_continuous b _ _ _).norm.measurable, fun _ => norm_nonneg _,
    a.r i, a.pos i, a.small i, a.cap i,
    fun x => (norm_pairSum_le hb _ _ _ x).trans (a.pairs i), he i⟩

end GaussCircle.Sieve.Separation
