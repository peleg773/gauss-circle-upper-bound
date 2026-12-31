module

public import GaussCircle.Parameters
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Inversion of the two tests (45) in §7.3.  For c = √(Ta)/8 we write
F = -A₂ and G = 2A₃.  The proof uses an exact factorization in the ratio
√x/√y to retain the gain from stationarity in (47). -/

@[expose] public noncomputable section
namespace GaussCircle.Cubic

open Real

def F (c q : ℝ) : ℝ := c / (√q)^3
def G (c q : ℝ) : ℝ := c / (√q)^5
def coeff (T a : ℝ) : ℝ := √(T*a)/8
def stretch (a b : ℝ) : ℝ := (b/a) ^ (1/5 : ℝ)
def center (c d l : ℝ) : ℝ := (d*c/l) ^ (2/3 : ℝ)

/-- The first test in (45) is modulo one. The second is Euclidean.
The tolerance Y here includes the factor 2 in G = 2A₃. -/
def Tests (c c' q q' X Y : ℝ) : Prop :=
  (∃ l : ℤ, |F c' q' - F c q - l| ≤ X) ∧ |G c' q' - G c q| ≤ Y

variable {c x y t : ℝ}

theorem F_pos (hc : 0 < c) (hx : 0 < x) : 0 < F c x := by
  unfold F
  positivity

theorem F_eq (c : ℝ) (hx : 0 < x) : F c x = x * G c x := by
  have hs := sqrt_pos_of_pos hx
  unfold F G
  field_simp
  rw [sq_sqrt hx.le]

private theorem ratio (c : ℝ) (hx : 0 < x) (hy : 0 < y) :
    let s := √x / √y
    F c y - F c x = F c x * (s^3 - 1) ∧
    G c y - G c x = G c x * (s^5 - 1) ∧
    y - x = x * (1/s^2 - 1) := by
  have hu := sqrt_pos_of_pos hx
  have hv := sqrt_pos_of_pos hy
  dsimp only
  unfold F G
  refine ⟨by field_simp, by field_simp, ?_⟩
  rw [div_pow, sq_sqrt hx.le, sq_sqrt hy.le]
  field_simp

/-- A bound for the quadratic coefficient using just the cubic test. -/
theorem transport (hc : 0 < c) (hx : 0 < x) (hy : 0 < y) :
    |F c y - F c x| ≤ x * |G c y - G c x| := by
  obtain ⟨hf, hg, _⟩ := ratio c hx hy
  have hs : 0 < √x / √y := by positivity
  have hG : 0 < G c x := by unfold G; positivity
  rw [hf, hg, F_eq c hx, mul_assoc, abs_mul, abs_mul, abs_mul, abs_of_pos hx, abs_of_pos hG]
  apply mul_le_mul_of_nonneg_left _ hx.le
  apply mul_le_mul_of_nonneg_left _ hG.le
  generalize √x / √y = s at *
  rcases le_total s 1 with h | h
  · have h3 : s^3 ≤ 1 := pow_le_one₀ hs.le h
    have h5 : s^5 ≤ s^3 := pow_le_pow_of_le_one hs.le h (by decide)
    rw [abs_of_nonpos (by linarith : s^3 - 1 ≤ 0), abs_of_nonpos (by linarith : s^5 - 1 ≤ 0)]
    linarith
  · have h3 : 1 ≤ s^3 := one_le_pow₀ h
    have h5 : s^3 ≤ s^5 := pow_le_pow_right₀ h (by decide)
    rw [abs_of_nonneg (by linarith : 0 ≤ s^3 - 1), abs_of_nonneg (by linarith : 0 ≤ s^5 - 1)]
    linarith

private theorem ratio_error {s : ℝ} (hs : 0 < s) (h : |s^3 - 1| ≤ t) (ht : t ≤ 1/2) :
    |1/s^2 - 1| ≤ 4*t ∧ |1/s^2 - 1 + 2/3 * (s^3 - 1)| ≤ 8*t^2 := by
  have ht0 := (abs_nonneg _).trans h
  have hs' : 1/2 ≤ s := by
    by_contra! h'
    have hp := pow_le_pow_left₀ hs.le h'.le 3
    linarith [(abs_le.mp h).1]
  have hs2 : 1/4 ≤ s^2 := by nlinarith
  constructor
  · have h' : |1 - s^2| ≤ |s^3 - 1| := by
      rw [abs_sub_comm, show s^2 - 1 = (s-1)*(s+1) by ring,
        show s^3 - 1 = (s-1)*(s^2+s+1) by ring, abs_mul, abs_mul,
        abs_of_pos (by positivity : 0 < s+1), abs_of_pos (by positivity : 0 < s^2+s+1)]
      exact mul_le_mul_of_nonneg_left (by nlinarith) (abs_nonneg _)
    rw [div_sub_one (by positivity : s^2 ≠ 0), abs_div, abs_of_pos (by positivity : 0 < s^2)]
    exact (div_le_iff₀ (by positivity : 0 < s^2)).mpr
      ((h'.trans h).trans (by nlinarith))
  · rw [show 1/s^2 - 1 + 2/3 * (s^3 - 1) =
        (s-1)^2 * (2*s^3 + 4*s^2 + 6*s + 3) / (3*s^2) by field_simp; ring,
      abs_of_nonneg (by positivity)]
    apply (div_le_iff₀ (by positivity : 0 < 3*s^2)).mpr
    calc
      _ ≤ (s-1)^2 * (6*(s^2+s+1)^2) := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        linarith [show 0 ≤ 6*s^4 + 10*s^3 + 14*s^2 + 6*s + 3 by positivity]
      _ = 6 * |s^3 - 1|^2 := by rw [sq_abs]; ring
      _ ≤ 6 * t^2 := by gcongr
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hs2 (sq_nonneg t)]

/-- Explicit inverse Taylor estimate, including its linear term. -/
theorem inverse_error (hc : 0 < c) (hx : 0 < x) (hy : 0 < y)
    (h : |F c y - F c x| ≤ F c x * t) (ht : t ≤ 1/2) :
    |y-x| ≤ 4*x*t ∧
    |y-x + (2*x/(3*F c x))*(F c y - F c x)| ≤ 8*x*t^2 := by
  have hf := F_pos hc hx
  obtain ⟨eqF, _, eqX⟩ := ratio c hx hy
  rw [eqF, abs_mul, abs_of_pos hf] at h
  obtain ⟨h₁, h₂⟩ := ratio_error (by positivity) ((mul_le_mul_iff_right₀ hf).mp h) ht
  rw [eqX, eqF]
  constructor
  · rw [abs_mul, abs_of_pos hx]
    linarith [mul_le_mul_of_nonneg_left h₁ hx.le]
  · rw [show ∀ u v : ℝ, x*u + (2*x/(3*F c x))*(F c x*v) = x*(u + 2/3*v)
          from fun _ _ => by field_simp, abs_mul, abs_of_pos hx]
    linarith [mul_le_mul_of_nonneg_left h₂ hx.le]


variable {T a b d l r q q' ε : ℝ}

/-- The rescaling by r takes the second coefficient to r times its old
value and preserves the third one exactly. -/
theorem rescale (hT : 0 < T) (ha : 0 < a) (hr : 0 < r)
    (hrb : r^5 = b/a) (hy : 0 < y) :
    F (coeff T b) (r*y) = r*F (coeff T a) y ∧
    G (coeff T b) (r*y) = G (coeff T a) y := by
  have hb : b = a*r^5 := by rw [hrb]; field_simp
  have hc : coeff T b = coeff T a * (√r)^5 := by
    unfold coeff
    have hp : ((√r)^5)^2 = r^5 := by rw [← pow_mul, Nat.mul_comm, pow_mul, sq_sqrt hr.le]
    rw [hb, ← mul_assoc, sqrt_mul (by positivity : 0 ≤ T*a), ← hp,
      sqrt_sq (by positivity : 0 ≤ (√r)^5)]
    ring
  have hs := sqrt_pos_of_pos hr
  have ht := sqrt_pos_of_pos hy
  unfold F G
  rw [hc, sqrt_mul hr.le]
  constructor
  · field_simp
    rw [sq_sqrt hr.le]
  · field_simp

theorem center_spec (hc : 0 < c) (hd : 0 < d) (hl : 0 < l) :
    0 < center c d l ∧ d * F c (center c d l) = l := by
  have hp : 0 < d*c/l := by positivity
  unfold F center
  refine ⟨by positivity, ?_⟩
  rw [sqrt_eq_rpow, ← Real.rpow_mul hp.le, ← Real.rpow_mul_natCast hp.le]
  norm_num
  field_simp

private theorem cancel_linear {z : ℝ}
    (hc : 0 < c) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hd : 0 < d) (hd' : d ≤ 1) (hε : 6*ε ≤ d)
    (h₁ : |F c y - F c x| ≤ F c x * ε)
    (h₂ : |F c z - F c x| ≤ F c x * (3*ε/d))
    (h₃ : |(1+d)*F c y - F c x - d*F c z| ≤ F c x * ε^2) :
    |(1+d)*y - x - d*z| ≤ 90*x*ε^2/d := by
  have hf := F_pos hc hx
  have hye := (inverse_error hc hx hy h₁ (by linarith)).2
  have hze := (inverse_error hc hx hz h₂ ((div_le_iff₀ hd).mpr (by linarith))).2
  let m := 2*x/(3*F c x)
  have hm : 0 < m := by unfold m; positivity
  have H₁ := mul_le_mul_of_nonneg_left hye (by positivity : 0 ≤ 1+d)
  have H₂ := mul_le_mul_of_nonneg_left hze hd.le
  have H₃ := mul_le_mul_of_nonneg_left h₃ hm.le
  rw [← abs_of_pos (show 0 < 1+d by positivity), ← abs_mul, abs_of_pos (by positivity : 0 < 1+d)] at H₁
  rw [← abs_of_pos hd, ← abs_mul, abs_of_pos hd] at H₂
  rw [← abs_of_pos hm, ← abs_mul, abs_of_pos hm] at H₃
  have e : m*(F c x * ε^2) = 2/3*x*ε^2 := by unfold m; field_simp
  rw [e] at H₃
  have hD : d*(8*x*(3*ε/d)^2) = 72*x*ε^2/d := by field_simp; ring
  rw [hD] at H₂
  have bound : (1+d)*(8*x*ε^2) + 72*x*ε^2/d + 2/3*x*ε^2 ≤ 90*x*ε^2/d := by
    have hz' : 0 ≤ x*ε^2 := by positivity
    have hu := mul_le_mul_of_nonneg_right hd' hz'
    have hv : x*ε^2 ≤ x*ε^2/d := (le_div_iff₀ hd).mpr (by linarith)
    rw [mul_assoc 72, mul_div_assoc, mul_assoc 90, mul_div_assoc 90]
    linarith
  apply le_trans _ bound
  change |(1+d)*(y-x + m*(F c y - F c x))| ≤ _ at H₁
  change |d*(z-x + m*(F c z - F c x))| ≤ _ at H₂
  rw [abs_le] at H₁ H₂ H₃ ⊢
  constructor <;> linarith only [H₁.1, H₁.2, H₂.1, H₂.2, H₃.1, H₃.2]

/-- Inversion in relative units.  The dimensionless tolerances are ε²
for the quadratic coefficient and ε for the cubic coefficient. Here y
denotes q'/(1+d). The integer lift l is supplied by the first test. -/
theorem invert_relative (hc : 0 < c) (hx : 0 < x) (hy : 0 < y)
    (hd : 0 < d) (hd' : d ≤ 1) (he : 0 ≤ ε) (hε : 6*ε ≤ d)
    (h₁ : |(1+d)*F c y - F c x - l| ≤ F c x * ε^2)
    (h₂ : |G c y - G c x| ≤ G c x * ε) :
    0 < l ∧ d*F c x/2 ≤ l ∧ l ≤ 2*d*F c x ∧
    |(1+d)*y - (1+d)*x| ≤ 8*x*ε ∧
    |x - center c d l| ≤ 12*x*ε/d ∧
    |(1+d)*y - x - d*center c d l| ≤ 90*x*ε^2/d := by
  have hf := F_pos hc hx
  have hF : |F c y - F c x| ≤ F c x * ε := by
    apply (transport hc hx hy).trans
    rw [F_eq c hx, mul_assoc]
    exact mul_le_mul_of_nonneg_left h₂ hx.le
  have hi : |l-d*F c x| ≤ F c x*(3*ε) := by
    have hh := mul_le_mul_of_nonneg_left hF (by positivity : 0 ≤ 1+d)
    rw [← abs_of_pos (show 0 < 1+d by positivity), ← abs_mul, abs_of_pos (by positivity : 0 < 1+d)] at hh
    have hb := mul_le_mul_of_nonneg_right hd' (mul_nonneg hf.le he)
    have hs := mul_le_mul_of_nonneg_left (show ε^2 ≤ ε by nlinarith) hf.le
    rw [abs_le] at hh h₁ ⊢
    constructor <;> linarith
  have hb := mul_le_mul_of_nonneg_left hε hf.le
  have hl : 0 < l := by linarith [(abs_le.mp hi).1, mul_pos hd hf]
  refine ⟨hl, by linarith [(abs_le.mp hi).1], by linarith [(abs_le.mp hi).2, mul_pos hd hf], ?_, ?_⟩
  · rw [← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < 1+d)]
    have hj := (inverse_error hc hx hy hF (by linarith)).1
    have h := mul_le_mul_of_nonneg_left hj (by positivity : 0 ≤ 1+d)
    linarith [mul_le_mul_of_nonneg_right hd' (show 0 ≤ x*ε by positivity)]
  obtain ⟨hz, heq⟩ := center_spec hc hd hl
  have hj : |F c (center c d l) - F c x| ≤ F c x * (3*ε/d) := by
    rw [← mul_div_assoc, le_div_iff₀ hd, mul_comm, ← abs_of_pos hd, ← abs_mul, abs_of_pos hd,
      mul_sub, heq]
    exact hi
  constructor
  · rw [abs_sub_comm]
    apply le_trans (inverse_error hc hx hz hj ((div_le_iff₀ hd).mpr (by linarith))).1
    exact le_of_eq (by ring)
  · apply cancel_linear hc hx hy hz hd hd' hε hF hj
    rwa [heq]


/-- For the integer harmonics the fifth root must be separated from 1. -/
theorem stretch_spec {H : ℝ} (hH : 0 < H) (ha : H ≤ a) (hab : a + 1 ≤ b)
    (hb : b ≤ 2*H) :
    let r := stretch a b
    0 < r ∧ r^5 = b/a ∧ 1 < r ∧ r ≤ 2 ∧ b-a ≤ 62*H*(r-1) := by
  have ha' : 0 < a := by linarith
  have hb' : 0 < b := by linarith
  let r := stretch a b
  have hr : 0 < r := by unfold r stretch; positivity
  have hr5 : r^5 = b/a := by
    unfold r stretch
    rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ b/a)]
    norm_num
  have h5 : 1 < r^5 ∧ r^5 ≤ 2 := by
    rw [hr5]
    exact ⟨(lt_div_iff₀ ha').mpr (by linarith), (div_le_iff₀ ha').mpr (by linarith)⟩
  have hr1 : 1 < r := lt_of_not_ge fun h => h5.1.not_ge (pow_le_one₀ hr.le h)
  have hr2 : r ≤ 2 := by
    by_contra! h
    linarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) h.le 5, h5.2]
  refine ⟨hr, hr5, hr1, hr2, ?_⟩
  have hgeo : r^4 + r^3 + r^2 + r + 1 ≤ 31 := by
    linarith [pow_le_pow_left₀ hr.le hr2 4, pow_le_pow_left₀ hr.le hr2 3, pow_le_pow_left₀ hr.le hr2 2]
  have hfac : b-a = a*(r^4+r^3+r^2+r+1)*(r-1) := by
    rw [show a*(r^4+r^3+r^2+r+1)*(r-1) = a*(r^5-1) by ring, hr5]
    field_simp
  rw [hfac]
  apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr hr1.le)
  linarith [mul_le_mul_of_nonneg_left hgeo ha'.le]

/-- Direct relative version of (45) ⇒ (47), with the original pair of
coefficients and a positive *integer* lift. -/
theorem invert_tests {X Y : ℝ} (hT : 0 < T) (ha : 0 < a) (hq : 0 < q) (hq' : 0 < q')
    (hr : 0 < r) (hrb : r^5 = b/a) (hrd : r = 1+d) (hd : 0 < d) (hd' : d ≤ 1)
    (he : 0 ≤ ε) (hε : 6*ε ≤ d) (hX : X ≤ F (coeff T a) q * ε^2)
    (hY : Y ≤ G (coeff T a) q * ε) (test : Tests (coeff T a) (coeff T b) q q' X Y) :
    ∃ l : ℤ, 0 < (l : ℝ) ∧ d*F (coeff T a) q/2 ≤ l ∧ (l : ℝ) ≤ 2*d*F (coeff T a) q ∧
      |q' - r*q| ≤ 8*q*ε ∧ |q - center (coeff T a) d l| ≤ 12*q*ε/d ∧
      |q' - q - d*center (coeff T a) d l| ≤ 90*q*ε^2/d := by
  obtain ⟨⟨l, hl⟩, h⟩ := test
  have hc : 0 < coeff T a := by unfold coeff; positivity
  have hy : 0 < q'/r := by positivity
  obtain ⟨hf, hg⟩ := rescale hT ha hr hrb hy
  rw [mul_div_cancel₀ _ hr.ne'] at hf hg
  rw [hf, congrArg (· * F (coeff T a) (q'/r)) hrd] at hl
  rw [hg] at h
  have inv := invert_relative hc hq hy hd hd' he hε (hl.trans hX) (h.trans hY)
  rw [← hrd, mul_div_cancel₀ _ hr.ne'] at inv
  exact ⟨l, inv⟩

end GaussCircle.Cubic
