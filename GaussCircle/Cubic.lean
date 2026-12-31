module

public import GaussCircle.CubicDual

/-! §7.3 Lemma 8. The main counting results are `spacing_all` for (45)
and `dual_spacing` for the Taylor coefficient vectors. The final theorem
`lemma8_of_46` uses only the prior reduction to (46). Here we record the
localization statements in the original scales explicitly. -/

@[expose] public noncomputable section
namespace GaussCircle.Cubic.Box

variable {s : Box} {a b i j : ℤ}

/-- The diagonal localization only needs the cubic test. -/
theorem diagonal_window (ha : a ∈ s.harmonics) (hi : i ∈ s.frequencies)
    (hj : j ∈ s.frequencies)
    (h : |G (coeff s.T a) j - G (coeff s.T a) i| ≤ s.Y) :
    |(j:ℝ) - i| ≤ 8*s.W := by
  have hx := q_pos hi
  have hi' := (mem_frequencies.mp hi).2
  have hu := s.Upos
  have hw := s.Wpos
  have hz := s.Zpos
  have hf : |F (coeff s.T a) j - F (coeff s.T a) i| ≤ F (coeff s.T a) i * (s.W/s.U) := by
    apply (transport (c_pos ha) hx (q_pos hj)).trans
    apply (mul_le_mul_of_nonneg_left (h.trans s.cub) hx.le).trans
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply le_trans _ (F_bounds ha hi).1
    rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < 64*s.U)]
    linarith [mul_le_mul_of_nonneg_right hi' hz.le]
  apply (inverse_error (c_pos ha) hx (q_pos hj) hf (by linarith [s.ratio_small.2])).1.trans
  field_simp
  linarith

/-- Equation (47) with b₀ = 2m-p and W = K T^x. For d in [D,2D],
the right sides can only increase on replacing d in their denominators
by D. The proof of the count uses the exact gap d instead. -/
theorem invert47 {K p m : ℝ} (hU : s.U = s.T^(p-m)) (hW : s.W = K*s.T^(x p m))
    (ha : a ∈ s.harmonics) (hb : b ∈ s.harmonics) (hab : a < b)
    (hi : i ∈ s.frequencies) (hj : j ∈ s.frequencies) (ht : s.fits a b i j) :
    let d := gap a b
    ∃ l : ℤ, 0 < (l:ℝ) ∧ d*s.Z/64 ≤ l ∧ (l:ℝ) ≤ 500*d*s.Z ∧
      |(j:ℝ) - (1+d)*i| ≤ 16*s.W ∧
      |(i:ℝ) - center (coeff s.T a) d l| ≤ 24*s.W/d ∧
      |(j:ℝ) - i - d*center (coeff s.T a) d l| ≤
        180*K^2*s.T^(-((2*m-p)/2))/d := by
  obtain ⟨l, hl, hl', hu, hv, hw⟩ := invert ha hb hab hi hj ht
  have hd := (gap_bounds ha hb hab).1
  have he : 180*(s.W^2/s.U) = 180*K^2*s.T^(-((2*m-p)/2)) := by
    rw [hW, hU, mul_pow, ← Real.rpow_mul_natCast s.Tpos.le, mul_div_assoc,
      ← Real.rpow_sub s.Tpos, ← mul_assoc]
    rw [show x p m * (↑(2:ℕ):ℝ) - (p-m) = -((2*m-p)/2) by unfold x; push_cast; ring]
  rw [he] at hw
  exact ⟨l, lt_of_lt_of_le (div_pos (mul_pos hd s.Zpos) (by norm_num)) hl, hl, hl', hu, hv, hw⟩

end GaussCircle.Cubic.Box
