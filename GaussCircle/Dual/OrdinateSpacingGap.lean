module

public import GaussCircle.Dual.PairLegendre

/-! Transferring the ordinate tolerance to reciprocal eighth roots in
[C, p. 15]. Comparing with the exponent −1 suffices for both steps. -/

@[expose] public noncomputable section
namespace GaussCircle.Dual.Pair
open Real

variable {x y hi r V v t H D : ℝ}

private theorem eighth_sub_le (xp : 0 < x) (xy : x ≤ y) :
    x^(-(1/8):ℝ) - y^(-(1/8):ℝ) ≤ x^(-(1/8):ℝ) * ((y-x)/y) := by
  have yp := xp.trans_le xy
  have ratio := Real.rpow_le_rpow_of_exponent_le ((one_le_div xp).mpr xy)
    (by norm_num : (-1:ℝ) ≤ -(1/8))
  rw [Real.rpow_neg_one, inv_div, Real.div_rpow yp.le xp.le] at ratio
  rw [le_div_iff₀ (by positivity)] at ratio
  rw [sub_div, div_self yp.ne', mul_sub, mul_one, mul_comm _ (x/y)]
  exact sub_le_sub_left ratio _

/-- The upper bound on t controls the inverse eighth root of the
normalized ordinate uniformly on the entire frequency rectangle. -/
theorem legendreY_inv_eighth_le (rp : 0 < r) (Vp : 0 < V) (hip : 0 < hi)
    (vl : V ≤ v) (tp : 0 < t) (tu : t ≤ hi*r*V) :
    (legendreY r V v t)^(-(1/8):ℝ) ≤ hi := by
  have vp := Vp.trans_le vl
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < r*V^(-(1/8):ℝ))).mp
  rw [← legendreY_gap rp Vp vp tp]
  refine (eighth_sub_le vp (le_add_of_nonneg_right tp.le)).trans ?_
  rw [add_sub_cancel_left, show r*V^(-(1/8):ℝ)*hi = V^(-(1/8):ℝ)*(hi*r) by ring]
  exact mul_le_mul (Real.rpow_le_rpow_of_nonpos Vp vl (by norm_num))
    ((div_le_iff₀ (add_pos vp tp)).mpr
      (tu.trans (mul_le_mul_of_nonneg_left (vl.trans (le_add_of_nonneg_right tp.le))
        (by positivity)))) (by positivity) (by positivity)

private theorem eighth_lipschitz (xp : 0 < x) (yp : 0 < y) (hip : 0 < hi)
    (hx : x^(-(1/8):ℝ) ≤ hi) (hy : y^(-(1/8):ℝ) ≤ hi) :
    |x^(-(1/8):ℝ) - y^(-(1/8):ℝ)| ≤ hi^9 * |x-y| := by
  have side {a b : ℝ} (ap : 0 < a) (bp : 0 < b) (ha : a^(-(1/8):ℝ) ≤ hi)
      (hb : b^(-(1/8):ℝ) ≤ hi) :
      a^(-(1/8):ℝ) - b^(-(1/8):ℝ) ≤ hi^9 * |a-b| := by
    rcases le_total a b with h | h
    · have inv : b⁻¹ ≤ hi^8 := by
        have pow := pow_le_pow_left₀ (by positivity) hb 8
        rw [← Real.rpow_mul_natCast bp.le, show -(1/8:ℝ) * (↑(8:ℕ):ℝ) = -1 by norm_num,
          Real.rpow_neg_one] at pow
        exact pow
      refine (eighth_sub_le ap h).trans ?_
      rw [div_eq_mul_inv, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
      exact (mul_le_mul ha (mul_le_mul_of_nonneg_left inv (sub_nonneg.mpr h))
        (mul_nonneg (sub_nonneg.mpr h) (by positivity)) hip.le).trans_eq (by ring)
    · exact (sub_nonpos.mpr (Real.rpow_le_rpow_of_nonpos bp h (by norm_num))).trans
        (by positivity)
  exact abs_sub_le_iff.mpr ⟨side xp yp hx hy,
    (side yp xp hy hx).trans_eq (by rw [abs_sub_comm])⟩

/-- The quantity to which the two-group argument is applied. -/
def ordinateGap (p : ℕ × ℕ) : ℝ :=
  (p.1:ℝ)^(-(1/8):ℝ) - ((p.1:ℝ)+p.2)^(-(1/8):ℝ)

/-- After cancellation of r, one can use V ≤ H to take the relative
Robert–Sargos tolerance proportional to V⁻². -/
theorem ordinateGap_near (rp : 0 < r) (Vp : 0 < V) (VH : V ≤ H) (hip : 0 < hi)
    (Dp : 0 < D) {p q : ℕ × ℕ}
    (hp : V ≤ (p.1:ℝ) ∧ 0 < (p.2:ℝ) ∧ (p.2:ℝ) ≤ hi*r*V)
    (hq : V ≤ (q.1:ℝ) ∧ 0 < (q.2:ℝ) ∧ (q.2:ℝ) ≤ hi*r*V)
    (near : |legendreY r V p.1 p.2 - legendreY r V q.1 q.2| ≤ D/(H*r*V)) :
    |ordinateGap p - ordinateGap q| ≤ hi^9*D/V^2 * V^(-(1/8):ℝ) := by
  have Hp := Vp.trans_le VH
  have xp := Vp.trans_le hp.1
  have yp := Vp.trans_le hq.1
  have diff := eighth_lipschitz (legendreY_pos rp Vp xp hp.2.1)
    (legendreY_pos rp Vp yp hq.2.1) hip
    (legendreY_inv_eighth_le rp Vp hip hp.1 hp.2.1 hp.2.2)
    (legendreY_inv_eighth_le rp Vp hip hq.1 hq.2.1 hq.2.2)
  have weak : D/(H*r*V) ≤ D/(V*r*V) :=
    div_le_div_of_nonneg_left Dp.le (by positivity)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right VH rp.le) Vp.le)
  rw [ordinateGap, ordinateGap, legendreY_gap rp Vp xp hp.2.1, legendreY_gap rp Vp yp hq.2.1,
    ← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < r*V^(-(1/8):ℝ))]
  refine (mul_le_mul_of_nonneg_left
    (diff.trans (mul_le_mul_of_nonneg_left (near.trans weak) (by positivity)))
    (by positivity)).trans_eq ?_
  field_simp

end GaussCircle.Dual.Pair
