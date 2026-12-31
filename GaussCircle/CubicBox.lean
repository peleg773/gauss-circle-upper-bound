module

public import GaussCircle.CubicInversion
public import Mathlib.Data.Int.Interval
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Uniform versions of the bounds in §7.3 on the full rectangle in (45).
W is a constant multiple of J, so the tolerances X, Y may include fixed
constants. We keep W²/U explicit in (47). -/

@[expose] public noncomputable section
namespace GaussCircle.Cubic

open Real Finset

structure Box where
  T : ℝ
  H : ℝ
  U : ℝ
  Z : ℝ
  W : ℝ
  X : ℝ
  Y : ℝ
  Tpos : 0 < T
  Hge : 1 ≤ H
  Upos : 0 < U
  Zpos : 0 < Z
  Wge : 1 ≤ W
  Xpos : 0 ≤ X
  scale : √(T*H) = Z*(√U)^3
  small : 372*H*W ≤ U
  quad : X ≤ Z/32*(W/U)^2
  cub : Y ≤ Z/(64*U)*(W/U)

namespace Box

variable (s : Box)

theorem Hpos : 0 < s.H := by linarith [s.Hge]
theorem Wpos : 0 < s.W := by linarith [s.Wge]
theorem ratio_small : 0 < s.W/s.U ∧ s.W/s.U ≤ 1/372 := by
  refine ⟨div_pos s.Wpos s.Upos, (div_le_iff₀ s.Upos).mpr ?_⟩
  linarith [s.small, mul_le_mul_of_nonneg_right s.Hge s.Wpos.le]

def harmonics : Finset ℤ := Ico ⌈s.H⌉ ⌈2*s.H⌉
def frequencies : Finset ℤ := Icc ⌈s.U/100⌉ ⌊2*s.U⌋
def fits (a b q q' : ℤ) : Prop := Tests (coeff s.T a) (coeff s.T b) q q' s.X s.Y

variable {s} {a b q q' : ℤ}

theorem mem_harmonics : a ∈ s.harmonics ↔ s.H ≤ (a:ℝ) ∧ (a:ℝ) < 2*s.H := by
  simp [harmonics, Int.ceil_le, Int.lt_ceil]

theorem mem_frequencies : q ∈ s.frequencies ↔ s.U/100 ≤ (q:ℝ) ∧ (q:ℝ) ≤ 2*s.U := by
  simp [frequencies, Int.ceil_le, Int.le_floor]

theorem a_pos (ha : a ∈ s.harmonics) : 0 < (a:ℝ) := s.Hpos.trans_le (mem_harmonics.mp ha).1

theorem q_pos (hq : q ∈ s.frequencies) : 0 < (q:ℝ) := by
  linarith [s.Upos, (mem_frequencies.mp hq).1]

theorem c_pos (ha : a ∈ s.harmonics) : 0 < coeff s.T a := by
  unfold coeff
  exact div_pos (sqrt_pos_of_pos (mul_pos s.Tpos (a_pos ha))) (by norm_num)

theorem F_bounds (ha : a ∈ s.harmonics) (hq : q ∈ s.frequencies) :
    s.Z/32 ≤ F (coeff s.T a) q ∧ F (coeff s.T a) q ≤ 250*s.Z := by
  obtain ⟨ha₁, ha₂⟩ := mem_harmonics.mp ha
  obtain ⟨hq₁, hq₂⟩ := mem_frequencies.mp hq
  have hT := s.Tpos
  have hH := s.Hpos
  have hU := s.Upos
  have hZ := s.Zpos
  have hq' := q_pos hq
  have ha' := a_pos ha
  have hs : √(s.T*s.H) ≤ √(s.T*a) := sqrt_le_sqrt (by gcongr)
  have ht : √(s.T*a) ≤ 2*√(s.T*s.H) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, sq_sqrt (by positivity : 0 ≤ s.T*s.H), sq_sqrt (by positivity : 0 ≤ s.T*a)]
    nlinarith
  have hu : √s.U ≤ 10*√(q:ℝ) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, sq_sqrt hU.le, sq_sqrt hq'.le]
    linarith
  have hv : √(q:ℝ)^3 ≤ 4*(√s.U)^3 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, ← pow_mul, ← pow_mul, show 3*2 = 2*3 by rfl, pow_mul, pow_mul,
      sq_sqrt hU.le, sq_sqrt hq'.le]
    linarith [pow_le_pow_left₀ hq'.le hq₂ 3, pow_pos hU 3]
  rw [s.scale] at hs ht
  unfold F coeff
  constructor
  · apply (le_div_iff₀ (by positivity : 0 < √(q:ℝ)^3)).mpr
    linarith [mul_le_mul_of_nonneg_left hv hZ.le]
  · apply (div_le_iff₀ (by positivity : 0 < √(q:ℝ)^3)).mpr
    linarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sqrt_nonneg _) hu 3) hZ.le]

def gap (a b : ℤ) : ℝ := stretch a b - 1

theorem gap_bounds (ha : a ∈ s.harmonics) (hb : b ∈ s.harmonics) (hab : a < b) :
    0 < gap a b ∧ gap a b ≤ 1 ∧ (b:ℝ)-a ≤ 62*s.H*gap a b ∧
    6*(s.W/s.U) ≤ gap a b := by
  have h : (a:ℝ) + 1 ≤ b := by exact_mod_cast (show a+1 ≤ b by omega)
  obtain ⟨_, _, h₁, h₂, h₃⟩ :=
    stretch_spec s.Hpos (mem_harmonics.mp ha).1 h (mem_harmonics.mp hb).2.le
  unfold gap
  refine ⟨by linarith, by linarith, h₃, ?_⟩
  apply (mul_le_mul_iff_right₀ (show 0 < 62*s.H by linarith [s.Hpos])).mp
  apply le_trans _ (show 1 ≤ 62*s.H*(stretch a b - 1) by linarith)
  rw [← mul_div_assoc, ← mul_div_assoc, div_le_iff₀ s.Upos]
  linarith [s.small]

/-- The range of the rounded integer and the two localization conclusions
on p. 28. In particular W²/U ≤ K²/√Z if W = KJ and J ≤ Uρ^(-1/4). -/
theorem invert (ha : a ∈ s.harmonics) (hb : b ∈ s.harmonics) (hab : a < b)
    (hq : q ∈ s.frequencies) (hq' : q' ∈ s.frequencies) (ht : s.fits a b q q') :
    let d := gap a b
    ∃ l : ℤ, d*s.Z/64 ≤ l ∧ (l:ℝ) ≤ 500*d*s.Z ∧
      |(q':ℝ) - (1+d)*q| ≤ 16*s.W ∧
      |(q:ℝ) - center (coeff s.T a) d l| ≤ 24*s.W/d ∧
      |(q':ℝ) - q - d*center (coeff s.T a) d l| ≤ 180*(s.W^2/s.U)/d := by
  have h : (a:ℝ) + 1 ≤ b := by exact_mod_cast (show a+1 ≤ b by omega)
  obtain ⟨hr, hrb, _⟩ :=
    stretch_spec s.Hpos (mem_harmonics.mp ha).1 h (mem_harmonics.mp hb).2.le
  obtain ⟨hd, hd', _, hε⟩ := gap_bounds ha hb hab
  obtain ⟨hf, hf'⟩ := F_bounds ha hq
  have hU := s.Upos
  have hZ := s.Zpos
  have hW := s.Wpos
  have hx := q_pos hq
  have hq₂ := (mem_frequencies.mp hq).2
  have hX := s.quad.trans (mul_le_mul_of_nonneg_right hf (sq_nonneg _))
  have hG : s.Z/(64*s.U) ≤ G (coeff s.T a) q := by
    apply (mul_le_mul_iff_right₀ hx).mp
    rw [← F_eq _ hx, ← mul_div_assoc, div_le_iff₀ (by positivity : 0 < 64*s.U)]
    linarith [mul_le_mul_of_nonneg_right hq₂ hZ.le, mul_le_mul_of_nonneg_right hf hU.le]
  have hY := s.cub.trans (mul_le_mul_of_nonneg_right hG s.ratio_small.1.le)
  obtain ⟨l, _, hl, hl', hu, hv, hw⟩ := invert_tests s.Tpos (a_pos ha) hx (q_pos hq') hr hrb
    (show stretch a b = 1+gap a b by unfold gap; ring) hd hd' s.ratio_small.1.le hε hX hY ht
  rw [show stretch a b = 1+gap a b by unfold gap; ring] at hu
  refine ⟨l, by linarith [mul_le_mul_of_nonneg_left hf hd.le],
    by linarith [mul_le_mul_of_nonneg_left hf' hd.le], hu.trans ?_, hv.trans ?_, hw.trans ?_⟩
  · field_simp
    linarith
  · field_simp
    linarith
  · field_simp
    linarith

end Box
end GaussCircle.Cubic
