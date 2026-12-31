/-
Adapted from Marcin Bartosiak's gauss-circle-23-74 (Apache-2.0).
Extended to both degrees and arbitrary row clips and scales. See PROVENANCE.md.
-/
module

public import GaussCircle.Dual.Taylor
public import GaussCircle.Dual.Averaging

/-! Passage from dual square-root sums to polynomial prefixes, common
to the fifth-coefficient sieve and the cubic argument on pp. 25–27. -/
set_option maxHeartbeats 1000000
@[expose] public noncomputable section
namespace GaussCircle.Dual
open Finset CommonPrime Real

def row (T ω : ℝ) (h q : ℕ) := osc (√(T*h*q) - ω*q)

def amplitude (T : ℝ) (s : ℕ × ℕ) := √(T*s.1*s.2)

def poly (k : Degree) (T ω : ℝ) (s : ℕ × ℕ) (r : ℝ) :=
  amplitude T s * (series k (r/s.2) - 1) - ω*r

theorem cubic_formula (T ω : ℝ) (s : ℕ × ℕ) (r : ℝ) :
    let a := amplitude T s
    let q := (s.2 : ℝ)
    poly .three T ω s r = (a/(2*q)-ω)*r - a/(8*q^2)*r^2 + a/(16*q^3)*r^3 := by
  dsimp only [poly, series]
  simp only [div_eq_mul_inv, mul_inv]
  ring

theorem sixth_formula (T ω : ℝ) (s : ℕ × ℕ) (r : ℝ) :
    let a := amplitude T s
    let q := (s.2 : ℝ)
    poly .six T ω s r = poly .three T ω s r - 5*a/(128*q^4)*r^4 +
      7*a/(256*q^5)*r^5 - 21*a/(1024*q^6)*r^6 := by
  dsimp only [poly, series, rootTaylor]
  simp only [div_eq_mul_inv, mul_inv]
  ring

theorem expansion {T : ℝ} (k : Degree) (ω : ℝ) (s : ℕ × ℕ) (r : ℕ)
    (hT : 0 ≤ T) (hq : 0 < (s.2 : ℝ)) :
    row T ω s.1 (s.2+r) = row T ω s.1 s.2 *
      osc (remainder k (amplitude T s) s.2 r) * osc (poly k T ω s r) := by
  have scaled : √(T*s.1*((s.2:ℝ)+r)) = amplitude T s * √(1+(r:ℝ)/s.2) := by
    rw [amplitude, ← Real.sqrt_mul (by positivity)]
    congr 1
    field_simp
  dsimp only [row]
  rw [Nat.cast_add, scaled, ← osc_add, ← osc_add]
  congr 1
  change _ = (amplitude T s - ω*s.2 + _) + _
  dsimp only [remainder, poly]
  ring

def sites (H : ℕ) (Q : Finset ℕ) := Ico H (2*H) ×ˢ Q

theorem clip (H : ℕ) (Q : Finset ℕ) (l u : ℕ → ℕ) (c : ℕ → ℂ)
    (incl : ∀ h ∈ Ico H (2*H), Ico (l h) (u h) ⊆ Q) (F : ℕ × ℕ → ℂ) :
    (∑ h ∈ Ico H (2*H), c h*∑ q ∈ Ico (l h) (u h),F (h,q)) =
      ∑ s ∈ sites H Q,(if s.2 ∈ Ico (l s.1) (u s.1) then c s.1 else 0)*F s := by
  rw [sites, sum_product]
  apply sum_congr rfl
  intro h hh
  rw [mul_sum]
  let A := Ico (l h) (u h)
  have eq : Q.filter (fun q ↦ q ∈ A) = A := by
    ext q
    simp only [mem_filter]
    exact and_iff_right_of_imp fun hq ↦ incl h hh hq
  change (∑ q ∈ A,c h*F (h,q))=∑ q ∈ Q,(if q ∈ A then c h else 0)*F (h,q)
  simp only [ite_mul, zero_mul, ← sum_filter, eq]

/-- The prefix length is common to the entire rectangle. The coefficients
may depend on the site but do not vary with the shift. -/
def PrefixBound (k : Degree) (T ω : ℝ) (Ω : Finset (ℕ × ℕ)) (J : ℕ) (B : ℝ) : Prop :=
  ∀ j ∈ Icc 1 J, ∀ d : ℕ × ℕ → ℂ, (∀ s ∈ Ω, ‖d s‖ ≤ 1) →
    ‖∑ s ∈ Ω, d s * ∑ r ∈ Icc 1 j, osc (poly k T ω s r)‖ ≤ B

theorem rows_of_prefix {k : Degree} {T ω C B : ℝ} {J H : ℕ} {Q : Finset ℕ}
    (hT : 0 ≤ T) (hJ : 1 ≤ J) (hC : 0 < C) (hB : 0 ≤ B)
    (positive : ∀ q ∈ Q, 0 < (q:ℝ))
    (scale : ∀ s ∈ sites H Q, amplitude T s * ((J:ℝ)/s.2)^(k.order+1) ≤ 2*C)
    (estimate : PrefixBound k T ω (sites H Q) J B)
    (l u : ℕ → ℕ) (c : ℕ → ℂ) (cu : ∀ h, ‖c h‖ ≤ 1)
    (incl : ∀ h ∈ Ico H (2*H), Ico (l h) (u h) ⊆ Q) :
    ‖∑ h ∈ Ico H (2*H), c h * ∑ q ∈ Ico (l h) (u h), row T ω h q‖ ≤
      2*(H:ℝ)*J + (1+2*π*C)*B/J := by
  have jp : 0 < (J:ℝ) := by exact_mod_cast (show 0 < J from hJ)
  let Ω := sites H Q
  let z := fun (s : ℕ × ℕ) (r : ℕ) ↦ osc (poly k T ω s r)
  let g := fun (s : ℕ × ℕ) ↦ (if s.2 ∈ Ico (l s.1) (u s.1) then c s.1 else 0)*row T ω s.1 s.2
  let w := fun (s : ℕ × ℕ) (r : ℕ) ↦ g s * osc (remainder k (amplitude T s) s.2 r)
  have gu (s : ℕ × ℕ) : ‖g s‖ ≤ 1 := by
    dsimp only [g,row]
    rw [norm_mul,osc_norm,mul_one]
    split_ifs <;> first | exact cu _ | simp
  have wu (s : ℕ × ℕ) : ‖w s J‖ ≤ 1 := by
    dsimp only [w]
    rw [norm_mul,osc_norm,mul_one]
    exact gu s
  have inc (s) (hs : s ∈ Ω) (r) (hr : r ∈ Ico 1 J) :
      ‖w s (r+1)-w s r‖ ≤ 2*π*C/(J:ℝ) := by
    dsimp only [w]
    rw [← mul_sub, norm_mul, Nat.cast_add_one]
    apply (mul_le_of_le_one_left (norm_nonneg _) (gu s)).trans
    exact variation k (sqrt_nonneg _) (positive s.2 (mem_product.mp hs).2) jp
      (scale s hs) (Nat.cast_nonneg r) (by exact_mod_cast (mem_Ico.mp hr).2)
  have main := mean_abel Ω hJ z w (by positivity : 0 < 2*π*C) hB
    (fun s _ ↦ wu s) inc estimate
  let F := fun (s : ℕ × ℕ) ↦ ∑ r ∈ range J,row T ω s.1 (s.2+(r+1))
  have roweq (s) (hs : s ∈ Ω) :
      (if s.2 ∈ Ico (l s.1) (u s.1) then c s.1 else 0)*F s =
        ∑ r ∈ Icc 1 J,w s r*z s r := by
    dsimp only [F]
    rw [positive_shift_range J (fun r ↦ row T ω s.1 (s.2+r)),mul_sum]
    apply sum_congr rfl
    intro r _
    rw [expansion k ω s r hT (positive _ (mem_product.mp hs).2)]
    dsimp only [w,g,z]
    ring
  have eq := clip H Q l u c incl F
  rw [sum_congr rfl roweq] at eq
  have err := mean_shift_error H J (row T ω) (fun h q ↦ (osc_norm _).le) l u c cu
  dsimp only at err
  rw [eq] at err
  have pr := (norm_le_norm_sub_add _ _).trans (add_le_add err main)
  rw [norm_mul, Complex.norm_natCast] at pr
  calc
    _ ≤ (2*(H:ℝ)*J^2+(1+2*π*C)*B)/(J:ℝ) := by
      apply (le_div_iff₀ jp).mpr
      linarith only [pr]
    _ = _ := by field_simp

end GaussCircle.Dual
