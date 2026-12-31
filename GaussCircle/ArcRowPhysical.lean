module

public import GaussCircle.ArcRowTransform

/-! Physical coordinates on the arc window and bounds for the row size. -/
@[expose] public noncomputable section
namespace GaussCircle.Arc.Third
open Real

theorem vertical {K t c : ℝ} (kp : 0 < K) (ht : 1 ≤ t) (hc : 2 ≤ c) {x : Point}
    (hx : x ∈ window K t c) :
    ∃ u ω : ℝ, 0 < u ∧ x = physical (x 0) (x 1) u ω ∧ |ω| ≤ 2*c^2 ∧
      √K/(2*c*t^2) ≤ √u ∧ √u ≤ c*√K/t^2 := by
  have tp := zero_lt_one.trans_le ht
  have cp : 0 < c := by linarith
  have xp := band_pos kp tp hc hx
  have lo : height K t/c ≤ x 2 := hx.1 2
  have hi : x 2 ≤ c*height K t := hx.2 2
  have h₃ : |x 3| ≤ c*height K t := abs_le.mpr ⟨hx.1 3, hx.2 3⟩
  have hh : height K t = √K/t^2 := by rw [height, zpow_neg, zpow_ofNat, div_eq_inv_mul]
  have hp : 0 < x 2/2 := by positivity
  refine ⟨(x 2/2)^2, x 3/(x 2/2), by positivity, ?_, ?_, ?_, ?_⟩
  · funext i
    fin_cases i <;> simp [physical, sqrt_sq hp.le, div_mul_cancel₀ _ hp.ne']
    ring
  · rw [abs_div, abs_of_pos hp, div_le_iff₀ hp]
    apply h₃.trans
    calc
      _ ≤ c*(x 2*c) := mul_le_mul_of_nonneg_left ((div_le_iff₀ cp).mp lo) cp.le
      _ = _ := by ring
  · rw [sqrt_sq hp.le]
    calc
      _ = height K t/c/2 := by rw [hh]; field_simp
      _ ≤ _ := div_le_div_of_nonneg_right lo (by norm_num)
  · rw [sqrt_sq hp.le]
    rw [hh] at hi
    exact (div_le_self xp.le (by norm_num)).trans (hi.trans_eq (mul_div_assoc _ _ _).symm)

theorem physical_bounds {K L t c ℓ u a : ℝ} (kp : 0 < K) (lp : 0 < L) (ht : 1 ≤ t)
    (hc : 2 ≤ c) (ha : K/c ≤ a) (ha' : a ≤ c*K) (hl : L/c ≤ ℓ) (hl' : ℓ ≤ c*L)
    (hu : √K/(2*c*t^2) ≤ √u) (hu' : √u ≤ c*√K/t^2) :
    L/((2*c^3)*t^2) ≤ size ℓ u a ∧ size ℓ u a ≤ (2*c^3)*L := by
  have cp : 0 < c := by linarith
  have tp := zero_lt_one.trans_le ht
  have ap := (div_pos kp cp).trans_le ha
  have ℓp := (div_pos lp cp).trans_le hl
  have cc : c ≤ c^2 := by nlinarith
  have sa : √a ≤ c*√K := by
    rw [sqrt_le_left (by positivity), mul_pow, sq_sqrt kp.le]
    exact ha'.trans (mul_le_mul_of_nonneg_right cc kp.le)
  have sk : √K ≤ c*√a := by
    rw [sqrt_le_left (by positivity), mul_pow, sq_sqrt ap.le]
    rw [div_le_iff₀ cp, mul_comm a] at ha
    exact ha.trans (mul_le_mul_of_nonneg_right cc ap.le)
  unfold size
  constructor
  · rw [le_div_iff₀ (sqrt_pos.mpr ap)]
    calc
      _ ≤ L/((2*c^3)*t^2)*(c*√K) := mul_le_mul_of_nonneg_left sa (by positivity)
      _ = L/c*(√K/(2*c*t^2)) := by field_simp
      _ ≤ _ := mul_le_mul hl hu (by positivity) ℓp.le
  · rw [div_le_iff₀ (sqrt_pos.mpr ap)]
    have su : √u ≤ c*(c*√a) :=
      hu'.trans ((div_le_self (by positivity) (one_le_pow₀ ht)).trans
        (mul_le_mul_of_nonneg_left sk cp.le))
    calc
      _ ≤ c*L*(c*(c*√a)) := mul_le_mul hl' su (sqrt_nonneg _) (by positivity)
      _ = c^3*L*√a := by ring
      _ ≤ (2*c^3)*L*√a := by linarith only [show 0 ≤ c^3*L*√a by positivity]

end GaussCircle.Arc.Third
