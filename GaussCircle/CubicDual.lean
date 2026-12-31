module

public import GaussCircle.CubicEstimate
public import GaussCircle.Dual.Lengths

/-! Interface with the Taylor coefficients and actual sites used by
the dual-row reduction. No injectivity of the coefficient map is assumed. -/

@[expose] public noncomputable section
namespace GaussCircle.Cubic

open Real Finset
open scoped Classical

def rectangle (H U : ℝ) : Finset (ℤ × ℤ) :=
  Ico ⌈H⌉ ⌈2*H⌉ ×ˢ integers (U/100) (2*U)

def testAt (T X Y : ℝ) (s t : ℤ × ℤ) : Prop :=
  Tests (coeff T s.1) (coeff T t.1) s.2 t.2 X Y

private theorem regroup (T H U X Y : ℝ) :
    pairCount T H U X Y =
      ∑ i ∈ rectangle H U, (((rectangle H U).filter (testAt T X Y i)).card:ℝ) := by
  unfold pairCount rectangle testAt
  dsimp only
  simp only [← sum_boole, sum_product]
  exact sum_congr rfl fun _ _ => sum_comm

/-- Project a sieve count onto the full ordered pair count of (45).
The map from indices to sites is injective, even when the coefficient
vectors may coincide. -/
theorem project_pairs {ι : Type*} [Fintype ι] {P : ι → ι → Prop}
    {T H U X Y : ℝ} (w : ι → ℤ × ℤ) (hw : Function.Injective w)
    (loc : ∀ i, w i ∈ rectangle H U) (ht : ∀ i j, P i j → testAt T X Y (w i) (w j)) :
    (Sieve.pairCount P:ℝ) ≤ pairCount T H U X Y := by
  let A := rectangle H U
  let n (i : ℤ × ℤ) := ((A.filter (testAt T X Y i)).card:ℝ)
  have hs : univ.image w ⊆ A := by
    intro i hi
    obtain ⟨j, _, rfl⟩ := mem_image.mp hi
    exact loc j
  rw [regroup, Sieve.pairCount, Nat.cast_sum]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (f := n) hs
    (fun _ _ _ => Nat.cast_nonneg _))
  rw [sum_image hw.injOn]
  apply sum_le_sum
  intro i _
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn w _ hw.injOn
  intro j hj
  exact mem_filter.mpr ⟨loc j, ht i j (mem_filter.mp hj).2⟩

def dualTest (X Y : ℝ) (x y : Sieve.Point) : Prop :=
  (∃ l : ℤ, |x 1 - y 1 - l| ≤ X) ∧ |x 2 - y 2| ≤ Y

/-- A₂ and A₃ in the dual polynomial. Our G is twice A₃. -/
theorem dual_coefficients {T : ℝ} (ht : 0 ≤ T) (ω : ℝ)
    (s : ℕ × ℕ) (hq : 0 < (s.2:ℝ)) :
    Dual.coeffs T ω s 1 = -F (coeff T s.1) s.2 ∧
    Dual.coeffs T ω s 2 = G (coeff T s.1) s.2/2 := by
  change -Dual.amplitude T s / (8*(s.2:ℝ)^2) = _ ∧
    Dual.amplitude T s / (16*(s.2:ℝ)^3) = _
  unfold Dual.amplitude F G coeff
  rw [sqrt_mul (by positivity : 0 ≤ T*s.1)]
  have hs := sqrt_pos_of_pos hq
  constructor
  · field_simp
    rw [show (√(s.2:ℝ))^4 = (s.2:ℝ)^2 by rw [show 4 = 2*2 by rfl, pow_mul, sq_sqrt hq.le]]
  · field_simp
    rw [show (√(s.2:ℝ))^6 = (s.2:ℝ)^3 by rw [show 6 = 2*3 by rfl, pow_mul, sq_sqrt hq.le]]
    ring

/-- An actual dual-site pair count, allowing additional tests in P and
arbitrary restrictions to subsets of the full rectangle. -/
theorem dual_pairs {T ω U X Y : ℝ} {H : ℕ} {Ω : Finset (ℕ × ℕ)}
    (ht : 0 ≤ T) (hu : 0 < U) (incl : Ω ⊆ Dual.sites H (Dual.band U))
    (P : Ω → Ω → Prop) (proj : ∀ i j, P i j →
      dualTest X Y (Dual.coeffs T ω i.val) (Dual.coeffs T ω j.val)) :
    (Sieve.pairCount P:ℝ) ≤ pairCount T H U X (2*Y) := by
  let w (i : Ω) : ℤ × ℤ := (i.val.1,i.val.2)
  have hw : Function.Injective w := by
    intro i j h
    apply Subtype.ext
    apply Prod.ext
    · exact Int.ofNat_inj.mp (congrArg Prod.fst h)
    · exact Int.ofNat_inj.mp (congrArg Prod.snd h)
  apply project_pairs w hw
  · intro i
    obtain ⟨ha,hq⟩ := mem_product.mp (incl i.property)
    obtain ⟨a,b⟩ := mem_Ico.mp ha
    rw [rectangle, mem_product, mem_Ico, Int.ceil_le, Int.lt_ceil, mem_integers]
    dsimp only [w]
    push_cast
    exact ⟨⟨by exact_mod_cast a, by exact_mod_cast b⟩, Dual.band_bounds hu hq⟩
  · intro i j h
    obtain ⟨⟨l, hl⟩, hg⟩ := proj i j h
    have hc (k : Ω) := dual_coefficients ht ω k.val
      (Dual.band_pos hu _ (mem_product.mp (incl k.property)).2)
    rw [(hc i).1, (hc j).1] at hl
    rw [(hc i).2, (hc j).2] at hg
    dsimp only [testAt, Tests, w]
    push_cast
    refine ⟨⟨l, ?_⟩, ?_⟩
    · rw [show ∀ a b : ℝ, -a - -b = b-a from fun _ _ => by ring] at hl
      exact hl
    · rw [abs_le] at hg ⊢
      constructor <;> linarith

/-- Apply the spacing result to dual rows at the rounded cubic length,
including the exact Euclidean cubic tolerance (not modulo one). -/
theorem dual_spacing {T ω p m C : ℝ} {H : ℕ} {Ω : Finset (ℕ × ℕ)}
    (hT : 1 ≤ T) (lo : 9/14 ≤ p) (hi : p ≤ 29/42) (ml : 1/2 - 9*p/56 ≤ m) (mh : m ≤ m₀ p)
    (hC : 1 ≤ C) (hh : (H:ℝ) = T^(h p m))
    (incl : Ω ⊆ Dual.sites H (Dual.band (T^(p-m)))) (P : Ω → Ω → Prop)
    (proj : ∀ i j, P i j →
      dualTest (C/(Dual.cubicLength T p m:ℝ)^2) (C/(Dual.cubicLength T p m:ℝ)^3)
        (Dual.coeffs T ω i.val) (Dual.coeffs T ω j.val)) :
    (Sieve.pairCount P:ℝ) / (H*T^(p-m))^2 ≤
      spacingConstant C*(1+log T) * T^(-(47*p/28 - 2*m)) := by
  have ht : 0 < T := by linarith
  have hc : 0 < C := by linarith
  have hh' := dual_pairs ht.le (by positivity : 0 < T^(p-m)) incl P proj
  rw [hh, ← mul_div_assoc] at hh'
  rw [hh]
  apply (div_le_div_of_nonneg_right hh' (sq_nonneg _)).trans
  exact spacing_all hT lo hi ml mh hC (by positivity) le_rfl le_rfl

end GaussCircle.Cubic
