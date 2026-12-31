module

public import GaussCircle.Dual.LongGeometry
public import GaussCircle.Dual.TinyCutoff

/-! Short bands and a logarithmic summation of the uniform bound on every band. -/
set_option maxHeartbeats 1500000
@[expose] public noncomputable section
namespace GaussCircle.Dual.Longer
open Pair Finset Real

variable {T ρ U r z K A δ : ℝ} {H q : ℕ}

theorem short (R : Rectangle T ρ U H) (hp : 0 < (H:ℝ))
    (rp : 0 < r) (ru : r ≤ 2000*2^6) (qh : (q:ℝ) ≤ H*r)
    {i : ℕ} (hi : 2^i < q)
    (h : ¬ (1 < (2:ℝ)^i*r ∧ (H:ℝ) < ((2:ℝ)^i)^3*r)) :
    High.bandMass T (Z ρ U r) (U*r) H q i ≤ 8*10^106*(Z ρ U r*(U*r)*H) := by
  let V := (2:ℝ)^i
  have vp : 0 < V := by unfold V; positivity
  have two : √V/√(H*r) ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact sqrt_le_sqrt ((show V ≤ (q:ℝ) by unfold V; exact_mod_cast hi.le).trans qh)
  have one : V*√(V*r/H) ≤ 1 := by
    rcases le_or_gt (V*r) 1 with a|a
    · exact (unit_slope rp hp vp a).trans two
    have b : V^3*r ≤ H := le_of_not_gt (fun hb => h ⟨a,hb⟩)
    apply le_of_sq_le_sq _ zero_le_one
    rw [mul_pow,Real.sq_sqrt (by positivity),one_pow,← mul_div_assoc,div_le_one hp]
    linarith only [b]
  have up := R.u
  have p := R.rho
  apply (second_band R hp rp ru q i).trans
  apply (mul_le_mul_of_nonneg_left (add_le_add one two)
    (by unfold Z; positivity : 0 ≤ 4*10^106*(Z ρ U r*(U*r)*H))).trans_eq
  ring

theorem column_sum (ht : 1 ≤ T) (dp : 0 < δ) (ap : 1 ≤ A)
    (hp : 0 < (H:ℝ)) (zp : 0 < z) (kp : 0 < K)
    (big : 2 ≤ q) (qt : (q:ℝ) ≤ T)
    (band : ∀ i : ℕ, 2^i < q → High.bandMass T z K H q i ≤ A*T^δ*(z*K*H)) :
    1+(∑ j ∈ range (q-1),column T z K H j)/(z*K*H) ≤
      (1+logCost δ*A)*T^(δ+δ) := by
  let n := Nat.log 2 (q-1)
  have tp := zero_lt_one.trans_le ht
  have lp := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have an := zero_lt_one.trans_le ap
  have num : (n:ℝ)+1 ≤ logCost δ*T^δ := by
    have np : 2^n ≤ q-1 := Nat.pow_log_le_self _ (by omega)
    have nq : (2:ℝ)^n ≤ q := by exact_mod_cast (show 2^n ≤ q by omega)
    have l := Real.log_le_log (by positivity) (nq.trans qt)
    rw [Real.log_pow] at l
    have c : (n:ℝ) ≤ 1/(δ*log 2)*T^δ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      linarith only [mul_le_mul_of_nonneg_left (l.trans (Real.log_le_rpow_div tp.le dp)) dp.le,
        (div_mul_cancel₀ (T^δ) dp.ne')]
    unfold logCost
    linarith only [c,Real.one_le_rpow ht dp.le]
  have a := aggregate_columns big (column T z K H) (fun _ => A*T^δ*(z*K*H))
    (le_refl 0) (le_refl 0) (by
      intro i hi
      simp only [zero_mul,zero_add]
      exact band i hi)
  simp only [mul_zero,zero_mul,zero_add,sum_const,card_range,nsmul_eq_mul,Nat.cast_add_one] at a
  have l := a.trans (mul_le_mul_of_nonneg_right num
    (by positivity : 0 ≤ A*T^δ*(z*K*H)))
  apply (add_le_add (Real.one_le_rpow ht (add_nonneg dp.le dp.le))
    (div_le_div_of_nonneg_right l (by positivity : 0 ≤ z*K*H))).trans_eq
  rw [Real.rpow_add tp]
  field_simp

end GaussCircle.Dual.Longer
