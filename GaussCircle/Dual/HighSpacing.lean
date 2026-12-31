module

public import GaussCircle.Dual.HighScales
public import GaussCircle.Dual.OrdinateSpacing

/-! Both counts in (4.16) at the physical parameters of the two sieves. -/
set_option maxHeartbeats 1400000
@[expose] public noncomputable section
namespace GaussCircle.Dual.Pair.High
open Real Finset MonomialSpacing

variable {T ρ U r ε : ℝ} {H q i : ℕ}

def xCost (ε : ℝ) := 2*10^12*(1+24/(ε/2))^2 + 32*10^36

namespace Good
variable (g : Good T ρ U r H q i)
include g

theorem count_x (ep : 0 < ε) :
    let z := Z ρ U r
    let K := U*r
    let Y := H*r*(2:ℝ)^i
    (Bx z K 1 Y (rectangle z K):ℝ) ≤ xCost ε*T^ε*(z*K+(z*K)^2/Y) := by
  intro z K Y
  have ht := g.ht
  have u1 := g.h1.trans g.hu
  have zt : z ≤ T :=
    (div_le_self (mul_pos g.rho g.rp).le (one_le_pow₀ u1)).trans
    ((mul_le_of_le_one_right g.rho.le g.r1).trans g.rt)
  have kt : K ≤ T := (mul_le_of_le_one_right g.u.le g.r1).trans g.ut
  have cap : (1:ℝ)+10^12*T ≤ T^(24:ℝ) := by
    have a : (4:ℝ)^23 ≤ T^23 := by gcongr
    rw [show (24:ℝ) = ↑(24:ℕ) by norm_num,Real.rpow_natCast,pow_succ]
    linarith only [mul_le_mul_of_nonneg_right a g.t.le,ht]
  simpa only [xCost,mul_one] using Bx_eps (by linarith : 1 ≤ T)
    (by norm_num : (0:ℝ) ≤ 24) ep g.zp g.kp (by norm_num : (0:ℝ) ≤ 1)
    (zero_lt_one.trans_le g.yp) (by change 1+10^12*z ≤ _; linarith)
    (by change 1+2*K ≤ _; linarith) (Subset.refl _)

theorem site_log (ep : 0 < ε) :
    log (2+(sites q i r).card:ℝ) ≤ 3/ε*T^ε := by
  have ht := g.ht
  have tp := g.t
  have cap : 2+((sites q i r).card:ℝ) ≤ T^3 := by
    nlinarith only [g.site_population,pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4) ht 2,
      mul_le_mul_of_nonneg_right ht (sq_nonneg T)]
  apply (log_le_log (by positivity) cap).trans
  rw [log_pow]
  push_cast
  apply (mul_le_mul_of_nonneg_left (Real.log_le_rpow_div tp.le ep) (by norm_num : (0:ℝ) ≤ 3)).trans_eq
  ring

end Good

theorem count_y (rs : RobertSargos) (ep : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T ρ U r : ℝ} {H q i : ℕ}, Good T ρ U r H q i →
      (By r ((2:ℝ)^i) 1 (H*r*(2:ℝ)^i) (sites q i r):ℝ) ≤ C*T^ε*((2:ℝ)^i)^2 := by
  obtain ⟨C,cp,b⟩ := By_eps rs ep (by norm_num : (0:ℝ) < 10^7) zero_lt_one
  refine ⟨C,cp,?_⟩
  intro T ρ U r H q i g
  have h := b (1/100) (2^i) H r (sites q i r) (by norm_num)
    (one_le_pow₀ (by decide)) (by exact_mod_cast g.vh) g.rp g.small (range_site g.rp)
  push_cast at h
  exact h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) g.vt ep.le) cp.le)
    (sq_nonneg _))

private theorem sqrt_pair {N V P : ℝ} (np : 0 < N) (vp : 0 < V) (pp : 0 < P) :
    √(N+N^2/(P*V))*V ≤ N*(V/√N + √V/√P) := by
  have sp : 0 < √P := by positivity
  have sn : 0 < √N := by positivity
  have sv : 0 < √V := by positivity
  have bound : √(N+N^2/(P*V)) ≤ √N + N/(√P*√V) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    rw [add_sq,Real.sq_sqrt np.le,div_pow,mul_pow,Real.sq_sqrt pp.le,Real.sq_sqrt vp.le]
    exact add_le_add_left (le_add_of_nonneg_right (by positivity)) _
  apply (mul_le_mul_of_nonneg_right bound vp.le).trans_eq
  field_simp
  ring_nf
  rw [Real.sq_sqrt np.le,Real.sq_sqrt vp.le]
  ring

theorem spacing_product (rs : RobertSargos) (ep : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T ρ U r : ℝ} {H q i : ℕ}, Good T ρ U r H q i →
      let V := (2:ℝ)^i
      let z := Z ρ U r
      let K := U*r
      let Y := H*r*V
      log (2+(sites q i r).card:ℝ) * √(Bx z K 1 Y (rectangle z K)) *
        √(By r V 1 Y (sites q i r)) ≤
          C*T^(ε+ε)*(z*K)*(V/√(z*K) + √V/√(H*r)) := by
  obtain ⟨C,cp,by'⟩ := count_y rs ep
  have xp : 0 < xCost ε := by unfold xCost; positivity
  refine ⟨3/ε*√(xCost ε)*√C,by positivity,?_⟩
  intro T ρ U r H q i g V z K Y
  have tp := g.t
  have zp := g.zp
  have kp := g.kp
  have vp : 0 < V := by unfold V; positivity
  have hp := g.hp
  have rp := g.rp
  have lp : 0 ≤ log (2+(sites q i r).card:ℝ) :=
    Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) (sites q i r).card])
  apply (mul_le_mul (mul_le_mul (g.site_log ep) (sqrt_le_sqrt (g.count_x ep))
    (by positivity) (by positivity)) (sqrt_le_sqrt (by' g)) (by positivity) (by positivity)).trans
  rw [sqrt_mul (by positivity : 0 ≤ xCost ε*T^ε), sqrt_mul xp.le,
    sqrt_mul (by positivity : 0 ≤ C*T^ε), sqrt_mul cp.le, Real.sqrt_sq vp.le,Real.rpow_add tp]
  rw [mul_assoc (3/ε*√(xCost ε)*√C*(T^ε*T^ε))]
  apply le_trans _ (mul_le_mul_of_nonneg_left (sqrt_pair (mul_pos zp kp) vp (mul_pos hp rp))
    (by positivity : 0 ≤ 3/ε*√(xCost ε)*√C*(T^ε*T^ε)))
  unfold V
  apply le_of_eq
  generalize h : T^ε = a
  have nn : 0 ≤ a := h ▸ (by positivity : 0 ≤ T^ε)
  ring_nf
  rw [Real.sq_sqrt nn]
  ring

end GaussCircle.Dual.Pair.High
