module

public import GaussCircle.ArcChartSites
public import GaussCircle.ArcChartMesh

/-! The total Jacobian-weighted patch volume over a subdivision of one period. -/
@[expose] public noncomputable section
namespace GaussCircle.Arc.Horizontal.Patch.Frame
open Sampling Real Set MeasureTheory

theorem mass {T W Y t K L C c B a b : ℝ} {n : ℕ} {P : Patch}
    (f : P.Frame T W Y t L C c B a b) (hc : 2 ≤ C) (hc' : 2 ≤ c)
    (yp : 0 < Y) (ht : 1 ≤ t) (kp : 0 < K) (lp : 0 < L) (bn : 0 ≤ b)
    (nb : (n:ℝ)*b = t^2) (scale : Y*t^2 ≤ c^2*(K*L)) :
    (n:ℝ)*(P.δ^2/P.L)*volume.real P.Q ≤ volume.real (window K t C)*(2*C^2*c^4) := by
  have tp := zero_lt_one.trans_le ht
  have vol : volume.real P.Q ≤ 2*C^2*c^2*Y*b := by
    have cp : 0 < C := by linarith only [hc]
    have cp' : 0 < c := by linarith only [hc']
    have low : 0 < Y/(8*C^2*c^2) := by positivity
    rw [Q, f.lo, f.hi, ← Icc_prod_Icc, measureReal_def, Measure.volume_eq_prod,
      Measure.prod_prod, Real.volume_Icc, Real.volume_Icc, sub_zero, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal bn, ENNReal.toReal_ofReal']
    exact mul_le_mul_of_nonneg_right (max_le (sub_le_self _ low.le) (by positivity)) bn
  have bound : Y*t^2/L ≤ c^2*K := (div_le_iff₀ lp).mpr (by rw [mul_assoc]; exact scale)
  have win : P.δ^2*K ≤ volume.real (window K t C) := by
    rw [Arc.window_volume kp tp hc, Arc.height, mul_pow, sq_sqrt kp.le, ← f.reg.scale]
    exact le_mul_of_one_le_left (by positivity)
      (by linarith only [pow_le_pow_left₀ (by norm_num) hc 2])
  rw [f.length]
  calc
    _ ≤ (n:ℝ)*(P.δ^2/L)*(2*C^2*c^2*Y*b) := mul_le_mul_of_nonneg_left vol (by positivity)
    _ = P.δ^2*(2*C^2*c^2)*(Y*t^2/L) := by rw [← nb]; ring
    _ ≤ P.δ^2*(2*C^2*c^2)*(c^2*K) := mul_le_mul_of_nonneg_left bound (by positivity)
    _ = P.δ^2*K*(2*C^2*c^4) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right win (by positivity)

end GaussCircle.Arc.Horizontal.Patch.Frame
