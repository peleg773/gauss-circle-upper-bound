module

public import GaussCircle.Dual.MonomialSpacingSum

/-! The first spacing estimate of [C, (4.16)] for the normalized
monomial of degrees 2 and 7. The count is over ordered pairs, including
the diagonal. No asymptotic lower bound on the parameters is needed. -/
@[expose] public noncomputable section
namespace GaussCircle.Dual.MonomialSpacing
open Finset Real

/-- The (n,k) coordinate in [C, p. 15]. -/
def x (z K : ℝ) (p : ℤ × ℤ) : ℝ := ((p.1 : ℝ)/z)^2 * ((p.2 : ℝ)/K)^7

/-- The integer rectangle used for n and k in the Fourier columns. -/
def rectangle (z K : ℝ) : Finset (ℤ × ℤ) :=
  ((Ioc (0:ℤ) ⌊10^12*z⌋).filter (fun n : ℤ => z/10^6 ≤ (n:ℝ))) ×ˢ
  ((Ioc (0:ℤ) ⌊2*K⌋).filter (fun k : ℤ => K ≤ (k:ℝ)))

/-- The ordered pair count on an arbitrary subset of the rectangle. -/
def Bx (z K D Y : ℝ) (Ω : Finset (ℤ × ℤ)) : ℕ :=
  ((Ω ×ˢ Ω).filter fun w => |x z K w.1 - x z K w.2| ≤ D/Y).card

variable {z K D Y : ℝ} {p q : ℤ × ℤ}

theorem mem_rectangle :
    p ∈ rectangle z K ↔ (0 < p.1 ∧ z/10^6 ≤ (p.1:ℝ) ∧ (p.1:ℝ) ≤ 10^12*z) ∧
      (0 < p.2 ∧ K ≤ (p.2:ℝ) ∧ (p.2:ℝ) ≤ 2*K) := by
  simp only [rectangle, mem_product, mem_filter, mem_Ioc, Int.le_floor]
  tauto

theorem x_lower (hz : 0 < z) (hK : 0 < K) (hp : p ∈ rectangle z K) :
    1/10^12 ≤ x z K p := by
  obtain ⟨⟨_, nl, _⟩, ⟨_, kl, _⟩⟩ := mem_rectangle.mp hp
  have n : 1/10^6 ≤ (p.1:ℝ) / z := (le_div_iff₀ hz).mpr (by linarith only [nl])
  have k : 1 ≤ (p.2:ℝ) / K := (one_le_div hK).mpr kl
  calc
    _ = (1/10^6 : ℝ)^2 * 1^7 := by norm_num
    _ ≤ _ := mul_le_mul (pow_le_pow_left₀ (by norm_num) n 2)
      (pow_le_pow_left₀ zero_le_one k 7) (by norm_num) (sq_nonneg _)

private theorem cast_toNat {n : ℤ} (hn : 0 < n) : (n.toNat : ℝ) = n := by
  rw [← Int.cast_natCast, Int.toNat_of_nonneg hn.le]

private theorem log_x (hz : 0 < z) (hK : 0 < K) (hp : p ∈ rectangle z K) :
    log (x z K p) = 2*(log p.1 - log z) + 7*(log p.2 - log K) := by
  have n : 0 < (p.1 : ℝ) := Int.cast_pos.mpr (mem_rectangle.mp hp).1.1
  have k : 0 < (p.2 : ℝ) := Int.cast_pos.mpr (mem_rectangle.mp hp).2.1
  rw [x, log_mul (by positivity) (by positivity), log_pow, log_pow,
    log_div n.ne' hz.ne', log_div k.ne' hK.ne']
  norm_num

private theorem log_tolerance {u v δ : ℝ} (hu : 1/10^12 ≤ u) (hv : 1/10^12 ≤ v)
    (near : |u - v| ≤ δ) : |log u - log v| ≤ 10^12*δ := by
  have hd := (abs_nonneg _).trans near
  have side {s t : ℝ} (hs : 1/10^12 ≤ s) (ht : 1/10^12 ≤ t) (diff : s-t ≤ δ) :
      log s - log t ≤ 10^12*δ := by
    have sp := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/10^12) hs
    have tp := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/10^12) ht
    rw [← log_div sp.ne' tp.ne']
    apply (log_le_sub_one_of_pos (div_pos sp tp)).trans
    rw [sub_le_iff_le_add, div_le_iff₀ tp]
    linarith only [diff, mul_le_mul_of_nonneg_left ht hd]
  exact abs_sub_le_iff.mpr ⟨side hu hv (abs_sub_le_iff.mp near).1,
    side hv hu (abs_sub_le_iff.mp near).2⟩

theorem near_logRatios (hz : 0 < z) (hK : 0 < K)
    (hp : p ∈ rectangle z K) (hq : q ∈ rectangle z K)
    (near : |x z K p - x z K q| ≤ D / Y) :
    |logRatio 2 (p.1.toNat,q.1.toNat) - logRatio 7 (q.2.toNat,p.2.toNat)| ≤ 10^12*(D/Y) := by
  have h := log_tolerance (x_lower hz hK hp) (x_lower hz hK hq) near
  rw [log_x hz hK hp, log_x hz hK hq] at h
  simp only [logRatio, cast_toNat (mem_rectangle.mp hp).1.1,
    cast_toNat (mem_rectangle.mp hp).2.1, cast_toNat (mem_rectangle.mp hq).1.1,
    cast_toNat (mem_rectangle.mp hq).2.1]
  convert h using 2
  ring

/-- Explicit form of [C, (4.16)] on any subset Ω. Both logarithms
are confined to the term linear in z K. -/
theorem Bx_le (hz : 0 < z) (hK : 0 < K) (hD : 0 ≤ D) (hY : 0 < Y)
    {Ω : Finset (ℤ × ℤ)} (sub : Ω ⊆ rectangle z K) :
    (Bx z K D Y Ω : ℝ) ≤
      (2*10^12)*(z*K)*(1 + log (1+10^12*z))*(1 + log (1+2*K)) +
      32*10^36*D*((z*K)^2/Y) := by
  let S := (Ω ×ˢ Ω).filter fun w => |x z K w.1 - x z K w.2| ≤ D / Y
  let f (w : (ℤ × ℤ) × (ℤ × ℤ)) := (w.1.1.toNat, w.2.1.toNat)
  let g (w : (ℤ × ℤ) × (ℤ × ℤ)) := (w.2.2.toNat, w.1.2.toNat)
  have loc (w) (hw : w ∈ S) : w.1 ∈ rectangle z K ∧ w.2 ∈ rectangle z K := by
    obtain ⟨m, _⟩ := mem_filter.mp hw
    exact ⟨sub (mem_product.mp m).1, sub (mem_product.mp m).2⟩
  apply le_trans (b := (10^12*z)*(2*K)*(1+log (1+10^12*z))*(1+log (1+2*K)) +
    8*(10^12*(D/Y))*((10^12*z)*(2*K))^2)
  · apply log_count S f g (by positivity) (by positivity) (by norm_num : (1:ℝ) ≤ 2)
      (by norm_num : (1:ℝ) ≤ 7) (by positivity)
    · intro w hw
      obtain ⟨m, n⟩ := loc w hw
      obtain ⟨⟨n₁, _, nu₁⟩, ⟨k₁, _, ku₁⟩⟩ := mem_rectangle.mp m
      obtain ⟨⟨n₂, _, nu₂⟩, ⟨k₂, _, ku₂⟩⟩ := mem_rectangle.mp n
      refine ⟨?_, ?_, near_logRatios hz hK m n (mem_filter.mp hw).2⟩
      · dsimp only [f]
        exact ⟨by omega, by omega, (cast_toNat n₁).trans_le nu₁, (cast_toNat n₂).trans_le nu₂⟩
      · dsimp only [g]
        exact ⟨by omega, by omega, (cast_toNat k₂).trans_le ku₂, (cast_toNat k₁).trans_le ku₁⟩
    · intro v hv w hw ef eg
      obtain ⟨mv, nv⟩ := loc v hv
      obtain ⟨mw, nw⟩ := loc w hw
      simp only [mem_rectangle] at mv nv mw nw
      simp only [f, g, Prod.mk.injEq] at ef eg
      exact Prod.ext (Prod.ext (by omega) (by omega)) (Prod.ext (by omega) (by omega))
  · exact le_of_eq (by ring)

theorem Bx_rectangle (hz : 0 < z) (hK : 0 < K) (hD : 0 ≤ D) (hY : 0 < Y) :
    (Bx z K D Y (rectangle z K) : ℝ) ≤
      (2*10^12)*(z*K)*(1 + log (1+10^12*z))*(1 + log (1+2*K)) +
      32*10^36*D*((z*K)^2/Y) :=
  Bx_le hz hK hD hY (Subset.refl _)

/-- The T^ε version in [C, (4.16)] when the two upper cutoffs plus
one are polynomially bounded in T. The displayed constant is independent
of T, Y, z, K and the choice of the set Ω. -/
theorem Bx_eps {T β ε : ℝ} (hT : 1 ≤ T) (hβ : 0 ≤ β) (hε : 0 < ε)
    (hz : 0 < z) (hK : 0 < K) (hD : 0 ≤ D) (hY : 0 < Y)
    (az : 1+10^12*z ≤ T^β) (aK : 1+2*K ≤ T^β)
    {Ω : Finset (ℤ × ℤ)} (sub : Ω ⊆ rectangle z K) :
    (Bx z K D Y Ω : ℝ) ≤ (2*10^12*(1+β/(ε/2))^2 + 32*10^36*D) *
      T^ε * (z*K + (z*K)^2/Y) := by
  have tp := zero_lt_one.trans_le hT
  have half := half_pos hε
  have cap (u : ℝ) (hu : 0 < u) (ht : u ≤ T^β) :
      1 + log u ≤ (1+β/(ε/2))*T^(ε/2) := by
    have l := log_le_log hu ht
    rw [log_rpow tp] at l
    calc
      _ ≤ T^(ε/2) + β*(T^(ε/2)/(ε/2)) :=
        add_le_add (one_le_rpow hT half.le)
          (l.trans (mul_le_mul_of_nonneg_left (log_le_rpow_div tp.le half) hβ))
      _ = _ := by ring
  have logs : (1 + log (1+10^12*z))*(1 + log (1+2*K)) ≤ (1+β/(ε/2))^2*T^ε := by
    apply (mul_le_mul (cap _ (by positivity) az) (cap _ (by positivity) aK)
      (add_nonneg zero_le_one (log_nonneg (by linarith))) (by positivity)).trans_eq
    rw [← sq, mul_pow, sq (T^(ε/2)), ← rpow_add tp, add_halves]
  apply (Bx_le hz hK hD hY sub).trans
  rw [add_mul, add_mul]
  apply add_le_add
  · rw [mul_assoc ((2:ℝ)*10^12*(z*K))]
    apply (mul_le_mul_of_nonneg_left logs (by positivity : 0 ≤ 2*10^12*(z*K))).trans
    rw [show 2*10^12*(z*K)*((1+β/(ε/2))^2*T^ε) =
      2*10^12*(1+β/(ε/2))^2*T^ε*(z*K) by ring]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)
  · exact mul_le_mul (le_mul_of_one_le_right (by positivity) (one_le_rpow hT hε.le))
      (le_add_of_nonneg_left (by positivity)) (by positivity) (by positivity)

end GaussCircle.Dual.MonomialSpacing
