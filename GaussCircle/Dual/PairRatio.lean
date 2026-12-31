module

public import GaussCircle.Dual.PairCurvature
public import GaussCircle.Dual.PairColumns

/-! Physical size of the ninth-root phase and its curvature on the entire
winding rectangle, with real harmonics including both endpoints. -/
set_option maxHeartbeats 1200000
@[expose] public noncomputable section
namespace GaussCircle.Dual.Pair
open Real

variable {T ρ U r k n x : ℝ} {H : ℕ}

structure InWindow (T ρ U r k n : ℝ) (H : ℕ) : Prop extends Rectangle T ρ U H where
  hp : 0 < (H:ℝ)
  rp : 0 < r
  ru : r ≤ 2000*2^6
  nl : Z ρ U r/10^6 ≤ n
  nu : n ≤ 10^12*Z ρ U r
  kl : U*r ≤ k
  ku : k ≤ 2*(U*r)

namespace InWindow
variable (w : InWindow T ρ U r k n H)
include w

theorem amplitude_bounds :
    H*r^9/10^10 ≤ shiftAmplitude T k n ∧ shiftAmplitude T k n ≤ 10^30*(H*r^9) := by
  have tp := w.t
  have up := w.u
  have rp := w.rp
  have zp : 0 < Z ρ U r := by have := w.rho; unfold Z; positivity
  have np : 0 < n := lt_of_lt_of_le (by positivity) w.nl
  have kp := (mul_pos up rp).trans_le w.kl
  have id : Z ρ U r ^ 2 * (U*r)^7 / T = H*r^9 := by
    unfold Z
    rw [div_pow,mul_pow,w.identity]
    field_simp
  have mono {a b c d : ℝ} (ap : 0 ≤ a) (cp : 0 ≤ c) (ab : a ≤ b) (cd : c ≤ d) :
      shiftAmplitude T c a ≤ shiftAmplitude T d b := by
    have := ap.trans ab
    unfold shiftAmplitude
    gcongr
  constructor
  · apply le_trans _ (mono (by positivity) (by positivity) w.nl w.kl)
    unfold shiftAmplitude
    rw [← id]
    field_simp
    nlinarith only [show 0 ≤ Z ρ U r ^ 2 * (U*r)^7 by positivity]
  · apply (mono np.le kp.le w.nu w.ku).trans
    unfold shiftAmplitude
    rw [← id]
    field_simp
    nlinarith only [show 0 ≤ Z ρ U r ^ 2 * (U*r)^7 by positivity]

theorem ratio_bounds (xl : (H:ℝ) ≤ x) (xu : x ≤ 2*H) :
    r/100 ≤ shiftRoot T k n/x^(1/9:ℝ) ∧ shiftRoot T k n/x^(1/9:ℝ) ≤ 10^4*r := by
  have rp := w.rp
  have hp := w.hp
  have xp := hp.trans_le xl
  obtain ⟨a,b⟩ := w.amplitude_bounds
  have ap : 0 < shiftAmplitude T k n := lt_of_lt_of_le (by positivity) a
  have eq : (shiftRoot T k n/x^(1/9:ℝ))^9 = shiftAmplitude T k n / x := by
    unfold shiftRoot
    rw [div_pow,← Real.rpow_mul_natCast ap.le,← Real.rpow_mul_natCast xp.le]
    norm_num
  constructor
  · apply le_of_pow_le_pow_left₀ (by decide : (9:ℕ) ≠ 0) (by unfold shiftRoot; positivity)
    rw [eq, le_div_iff₀ xp]
    apply (mul_le_mul_of_nonneg_left xu (by positivity : 0 ≤ (r/100)^9)).trans
    apply le_trans _ a
    linarith only [show 0 ≤ H*r^9 by positivity]
  · apply le_of_pow_le_pow_left₀ (by decide : (9:ℕ) ≠ 0) (by positivity)
    rw [eq, div_le_iff₀ xp]
    apply b.trans
    apply le_trans _ (mul_le_mul_of_nonneg_left xl (by positivity : 0 ≤ (10^4*r)^9))
    linarith only [show 0 ≤ H*r^9 by positivity]

theorem curvature_bounds (xl : (H:ℝ) ≤ x) (xu : x ≤ 2*H) :
    r/(10^4*H) ≤ curvature T k n x ∧ curvature T k n x ≤ 10^85*r/H := by
  let y := shiftRoot T k n/x^(1/9:ℝ)
  obtain ⟨a,b⟩ := w.ratio_bounds xl xu
  have rp := w.rp
  have hp := w.hp
  have xp := hp.trans_le xl
  have yp : 0 < y := lt_of_lt_of_le (by positivity) a
  have ym : 1+y ≤ 10^10 := by unfold y; linarith only [b,w.ru]
  change _ ≤ 8*y/(9*x)*(1+y)^7 ∧ 8*y/(9*x)*(1+y)^7 ≤ _
  constructor
  · apply le_trans _ (le_mul_of_one_le_right (by positivity : 0 ≤ 8*y/(9*x))
      (one_le_pow₀ (by linarith : 1 ≤ 1+y) (n:=7)))
    calc
      _ ≤ 8*(r/100)/(9*(2*H)) := by field_simp; linarith
      _ ≤ 8*y/(9*x) := by gcongr
  · calc
      _ ≤ 8*(10^4*r)/(9*H)*(10^10)^7 := by gcongr
      _ ≤ _ := by field_simp; linarith

end InWindow
end GaussCircle.Dual.Pair
