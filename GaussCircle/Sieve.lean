module

public import GaussCircle.LayerCake

/-! The dependence on J, D, Δ, B and L in the passage from (36) to (35).
μ is the measure weighted by the absolute density after convolution. The
level estimate and the squared Cauchy–Schwarz bound are explicit inputs. -/
@[expose] public noncomputable section
open MeasureTheory
namespace GaussCircle.Sieve

/-- For a tail of order 2q before Cauchy–Schwarz, this is its cutoff
in units of J, including the contribution from all L points. -/
def root (q X L : ℝ) := (X / L^2) ^ ((2*q)⁻¹)

theorem root_pos {L X : ℝ} (hL : 0 < L) (hX : 0 < X) (q : ℝ) : 0 < root q X L :=
  Real.rpow_pos_of_pos (by positivity) _

theorem calibrate {L X J t q : ℝ} (hL : 0 < L) (hX : 0 < X) (hJ : 0 < J)
    (ht : 0 < t) (hq : 0 < q) :
    (L * tail (J * root q X L) q t)^2 = X * J ^ (2*q) / t ^ (2*q) := by
  have hR := root_pos hL hX q
  have hr : (root q X L) ^ (2*q) = X/L^2 :=
    Real.rpow_inv_rpow (by positivity) (by positivity)
  unfold tail
  rw [mul_pow, mul_pow, Real.rpow_neg ht.le, inv_pow,
    ← Real.rpow_mul_natCast (mul_pos hJ hR).le, ← Real.rpow_mul_natCast ht.le,
    show q * (↑(2:ℕ) : ℝ) = 2*q by push_cast; ring,
    Real.mul_rpow hJ.le hR.le, hr]
  field_simp

theorem tail_comparison {x a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hs : x^2 ≤ a^2 + b^2 + c^2) : x ≤ a + b + c := by
  have ht : x^2 ≤ (a + b + c)^2 := by
    nlinarith [mul_nonneg ha hb, mul_nonneg ha hc, mul_nonneg hb hc]
  exact le_of_sq_le_sq ht (by positivity)

/-- A weight with total mass at most L and squared superlevel bound
as on p. 22 gives the three terms of (35). K absorbs the common loss.
The smoothing and the level estimates leading to the premises remain open. -/
theorem integrated {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (hf : Integrable f μ) (hn : 0 ≤ᵐ[μ] f) {J L D Δ B K : ℝ}
    (hJ : 0 < J) (hL : 0 < L) (hD : 0 < D) (hΔ : 0 < Δ) (hB : 0 < B)
    (hK : 0 < K) (mass : ∀ t : ℝ, 0 < t → μ.real {x | t < f x} ≤ L)
    (levels : ∀ t : ℝ, 0 < t → (μ.real {x | t < f x})^2 ≤
      K * J^15 * D * Δ * B *
        (J^15/(Δ*t^30) + Δ^(-(1/6 : ℝ))*J^7/(D*t^22) + J^21/t^42)) :
    ∫ x, f x ∂μ ≤ 2*J*L *
      (root 15 (K*D*B) L + root 11 (K*Δ^(5/6 : ℝ)*B) L + root 21 (K*D*Δ*B/J^6) L) := by
  have ha : 0 < K*D*B := by positivity
  have hb : 0 < K*Δ^(5/6 : ℝ)*B := by positivity
  have hc : 0 < K*D*Δ*B/J^6 := by positivity
  let a := J * root 15 (K*D*B) L
  let b := J * root 11 (K*Δ^(5/6 : ℝ)*B) L
  let c := J * root 21 (K*D*Δ*B/J^6) L
  have ap : 0 < a := mul_pos hJ (root_pos hL ha _)
  have bp : 0 < b := mul_pos hJ (root_pos hL hb _)
  have cp : 0 < c := mul_pos hJ (root_pos hL hc _)
  have he : Δ^(5/6 : ℝ) = Δ * Δ^(-(1/6 : ℝ)) := by
    rw [show (5/6:ℝ) = 1 + -(1/6) by norm_num, Real.rpow_add hΔ, Real.rpow_one]
  refine le_trans (three_tails hf hn hL ap bp cp mass ?_) (le_of_eq ?_)
  · intro t ht
    rw [mul_add, mul_add]
    refine tail_comparison (by unfold tail; positivity) (by unfold tail; positivity)
      (by unfold tail; positivity) ((levels t ht).trans (le_of_eq ?_))
    unfold a b c
    rw [calibrate hL ha hJ ht (by norm_num), calibrate hL hb hJ ht (by norm_num),
      calibrate hL hc hJ ht (by norm_num), he]
    norm_num [Real.rpow_ofNat]
    field_simp
  · unfold a b c
    ring

end GaussCircle.Sieve
