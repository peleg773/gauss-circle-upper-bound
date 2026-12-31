module

public import GaussCircle.CubicCurve

/-! Complete spacing estimate of Lemma 8, from (45) through the sum
over harmonic pairs on p. 29. We use a slightly shorter cutoff d/E
in place of d^(2/7)/E. This loses only the logarithm in the final sum. -/

@[expose] public noncomputable section
namespace GaussCircle.Cubic.Box

open Real Finset

variable {s : Box} {a b : ℤ} {E : ℝ}

/-- E represents T^(-η₁), so E⁷ Z³ = U. Smallness of the rounding
tolerance here only concerns the numerator, before division by d.
We impose the smallness condition on W²/U directly. This also permits
E > 1, when the nonzero frequency range v ≤ d/E is empty. -/
structure Range (s : Box) (E : ℝ) : Prop where
  gap : 62*s.H ≤ s.Z
  rounding : 180*(s.W^2/s.U) ≤ E
  small : s.W^2/s.U ≤ 1
  large : 1 ≤ s.U*E
  square : 1 ≤ s.Z*E^2
  cutoff : s.U ≤ E^7*s.Z^3

theorem Range.pos (r : Range s E) : 0 < E :=
  lt_of_lt_of_le (mul_pos (by norm_num) (div_pos (sq_pos_of_pos s.Wpos) s.Upos)) r.rounding

theorem Range.Zge (r : Range s E) : 1 ≤ s.Z := by linarith [r.gap,s.Hge]

/-- The one-dimensional count after (47), uniform in the gap. -/
theorem count_rounded (r : Range s E) (ha : a ∈ s.harmonics) (hb : b ∈ s.harmonics)
    (hab : a < b) : s.rounded a b ≤ 10^50*s.Z*E := by
  let d := gap a b
  have hu := s.Upos
  have hz := s.Zpos
  have he := r.pos
  obtain ⟨hd, hd', hg, _⟩ := gap_bounds ha hb hab
  have hgap : 1 ≤ d*s.Z := by
    have hh : (a:ℝ) + 1 ≤ b := by exact_mod_cast (show a+1 ≤ b by omega)
    unfold d
    linarith [mul_le_mul_of_nonneg_right r.gap hd.le]
  have hD : 0 < E/d := div_pos he hd
  have ht : 0 ≤ s.tolerance d := by unfold tolerance d; positivity
  have ht' : s.tolerance d ≤ E/d := div_le_div_of_nonneg_right r.rounding hd.le
  have hb' : 1 ≤ s.Z*E := by
    rcases le_total E 1 with hE | hE
    · have h := mul_le_mul_of_nonneg_left hE (mul_pos hz he).le
      linarith [r.square]
    · exact one_le_mul_of_one_le_of_one_le r.Zge hE
  have hm : d*s.Z ≤ (s.Z*E)^2 := by
    unfold d
    linarith [mul_le_mul_of_nonneg_right hd' hz.le, mul_le_mul_of_nonneg_left r.square hz.le]
  have hf (v : ℕ) (hv : 0 < v) (hv' : (v:ℝ)*(E/d) ≤ 1) :
      ‖∑ i ∈ s.window d, GaussCircle.e (v*(d*center (coeff s.T a) d i))‖ ≤ 10^49*(s.Z*E) := by
    have hv₁ : 1 ≤ (v:ℝ) := by exact_mod_cast hv
    have hv₀ : 0 < (v:ℝ) := by linarith
    have hd₀ : 0 < d := hd
    have hd₁ : d ≤ 1 := hd'
    apply window_sum ha hd hv₀ hb' hm
    · have h := mul_le_mul hv₁ r.large (by norm_num) hv₀.le
      linarith [mul_le_mul_of_nonneg_right h (mul_pos hd₀ hz).le]
    · have hh : (v:ℝ)*E ≤ 1 := by
        rw [← mul_div_assoc, div_le_iff₀ hd₀] at hv'
        linarith
      have h₁ : (v:ℝ)*s.U ≤ E^6*s.Z^3 := by
        apply (mul_le_mul_iff_left₀ he).mp
        linarith [mul_le_mul_of_nonneg_right hh hu.le, r.cutoff]
      have h₂ : d^4 ≤ 1 := pow_le_one₀ hd₀.le hd₁
      linarith [mul_le_mul_of_nonneg_right h₁ (pow_nonneg hz.le 3),
        mul_le_mul_of_nonneg_right h₂ (show 0 ≤ (v:ℝ)*s.U*s.Z^3 by positivity)]
  have hcard : ((s.window d).card : ℝ) ≤ 501*d*s.Z :=
    (count_integers (show d*s.Z/64 ≤ 500*d*s.Z by linarith)).trans (by linarith)
  apply (discrepancy (s.window d) (fun i => d*center (coeff s.T a) d i) ht ht' hD
    (by positivity : 0 ≤ 10^49*(s.Z*E)) hf).trans
  have h₁ : ((s.window d).card:ℝ)*(E/d) ≤ 501*s.Z*E := by
    apply (mul_le_mul_of_nonneg_right hcard hD.le).trans
    have hd₀ : 0 < d := hd
    exact le_of_eq (by field_simp)
  linarith [mul_pos hz he]

/-- Both terms of the bound for B on p. 29. There is no analytic input
hypothesis, only the size conditions on the lengths and tolerances. -/
theorem spacing (r : Range s E) :
    s.B ≤ 10^8*s.H*s.U*(1+s.W*s.Z/s.U) +
      10^55*s.H^2*s.W*s.Z*E*(1+log s.H) := by
  have he := r.pos
  have hu := s.Upos
  have hz := s.Zpos
  have hh := s.Hpos
  have hw := s.Wpos
  have hl := log_nonneg s.Hge
  have hx : s.U*s.X/s.Z ≤ 1 := by
    have h₁ : s.W^2/s.U ≤ 1 := r.small
    calc
      _ ≤ s.U*(s.Z/32*(s.W/s.U)^2)/s.Z := by
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left s.quad hu.le) hz.le
      _ = s.W^2/s.U/32 := by field_simp
      _ ≤ _ := by linarith
  apply (s.total (by positivity : 0 ≤ 10^50*s.Z*E) (fun _ ha _ hb => count_rounded r ha hb)).trans
  apply add_le_add
  · unfold diagonalBound
    have h₂ : 1 + 1024*s.U*s.X/s.Z ≤ 1025 := by
      rw [mul_assoc, mul_div_assoc]; linarith
    apply le_trans (b := 2*s.H*(3*s.U*((1+1000*s.Z*(s.W/s.U))*1025)))
    · gcongr
    · rw [show s.W*s.Z/s.U = s.Z*(s.W/s.U) by ring]
      linarith [show 0 < s.H*s.U*(s.Z*(s.W/s.U)) by positivity, mul_pos hh hu]
  · linarith [show 0 ≤ s.H^2*s.W*s.Z*E*(1+log s.H) by positivity]

end GaussCircle.Cubic.Box
