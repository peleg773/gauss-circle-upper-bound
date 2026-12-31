module

public import GaussCircle.SamplePowers
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! The prefactor and the volume in (42) for real scales, including
the logarithmic retreat of §7.4. The comparison constant c covers
dyadic choices of K and L as well as rounding N and R. -/
set_option maxHeartbeats 1000000
@[expose] public noncomputable section
namespace GaussCircle.Sampling
open Real GaussCircle.Dual

def retreat (T u : ℝ) := if u = 0 then 1 else log T

def comparable (c x y : ℝ) := y/c ≤ x ∧ x ≤ c*y

structure Scales (T p m u c k N R K L : ℝ) : Prop where
  k_nonneg : 0 ≤ k
  n_pos : 0 < N
  r_pos : 0 < R
  k_pos : 0 < K
  l_pos : 0 < L
  dissection : comparable c N (T^(n p m u)/retreat T u)
  modulus : comparable c R (T^(rExp p m u) * √(retreat T u))
  denom : T^k ≤ c * (T^(h p m)/R)
  horizontal : comparable c K (N*T^k/R)
  vertical : comparable c L (T^(h p m)*T^k/R)

def prefactor (H R Q K L : ℝ) := R^2*√(K*L)/(H*Q)
def volume (H N R Q : ℝ) := H^4*N^2*Q^2/R^8

namespace Scales

variable {T p m u c k N R K L : ℝ} (s : Scales T p m u c k N R K L)

theorem retreat_ge (ht : 4 ≤ T) (u : ℝ) : 1 ≤ retreat T u := by
  unfold retreat
  split
  · exact le_rfl
  rw [← Real.exp_le_exp, Real.exp_log (by linarith)]
  linarith [Real.exp_one_lt_d9]

include s

theorem n_le (ht : 4 ≤ T) (hc : 1 ≤ c) : N ≤ c*T^(n p m u) :=
  s.dissection.2.trans (mul_le_mul_of_nonneg_left
    (div_le_self (Real.rpow_nonneg (by linarith) _) (retreat_ge ht u))
    (by linarith))

theorem r_ge (ht : 4 ≤ T) (hc : 1 ≤ c) : T^(rExp p m u)/c ≤ R := by
  have hs : 1 ≤ √(retreat T u) := by
    have h := retreat_ge ht u
    exact (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  have ht' : 0 < T := by linarith
  exact le_trans (div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity) hs)
    (by linarith)) s.modulus.1

theorem front_size (ht : 4 ≤ T) (hc : 1 ≤ c) :
    Size T (prefactor (T^(h p m)) R (T^k*R) K L) (c^2) (front p m u) := by
  have ht' : 0 < T := by linarith
  have cp : 0 < c := by linarith
  have hp := s.r_pos
  have hn := s.n_pos
  have hk := s.k_pos
  have hl := s.l_pos
  refine ⟨by unfold prefactor; positivity,by positivity,?_⟩
  apply le_of_sq_le_sq _ (by positivity)
  rw [prefactor,div_pow,mul_pow,Real.sq_sqrt (by positivity)]
  let H := T^(h p m)
  have hh : 0 < H := by unfold H; positivity
  calc
    _ ≤ (R^2)^2 * (c*(N*T^k/R)*(c*(H*T^k/R))) / (H*(T^k*R))^2 := by
      have h₁ := s.horizontal.2
      have h₂ : L ≤ c*(H*T^k/R) := s.vertical.2
      gcongr
    _ = c^2*N/H := by field_simp
    _ ≤ c^2*(c*T^(n p m u))/H := by have := s.n_le ht hc; gcongr
    _ = c^3*T^(front p m u*↑(2:ℕ)) := by
      rw [show front p m u*↑(2:ℕ) = n p m u-h p m by unfold front; push_cast; ring,
        Real.rpow_sub ht']
      unfold H
      ring
    _ ≤ _ := by
      rw [Real.rpow_mul_natCast ht'.le, mul_pow,← pow_mul]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hc (by decide)) (by positivity)

theorem volume_size (ht : 4 ≤ T) (hc : 1 ≤ c) :
    Size T (volume (T^(h p m)) N R (T^k*R)) (c^8) (volumePower p m u k) := by
  have ht' : 0 < T := by linarith
  have cp : 0 < c := by linarith
  have hp := s.r_pos
  have hn := s.n_pos
  refine ⟨by unfold volume; positivity,by positivity,?_⟩
  calc
    _ = (T^(h p m))^4*N^2*(T^k)^2/R^6 := by unfold volume; field_simp
    _ ≤ (T^(h p m))^4*(c*T^(n p m u))^2*(T^k)^2/(T^(rExp p m u)/c)^6 := by
      have := s.n_le ht hc
      have := s.r_ge ht hc
      gcongr
    _ = _ := by
      rw [show volumePower p m u k =
        h p m*↑(4:ℕ)+n p m u*↑(2:ℕ)+k*↑(2:ℕ)-rExp p m u*↑(6:ℕ)
          by unfold volumePower; push_cast; ring, Real.rpow_sub ht',Real.rpow_add ht',
        Real.rpow_add ht']
      simp only [Real.rpow_mul_natCast ht'.le]
      field_simp

end Scales
end GaussCircle.Sampling
