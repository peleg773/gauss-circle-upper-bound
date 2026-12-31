module

public import GaussCircle.Dual.HighWindow
public import GaussCircle.Dual.HighSieve
public import GaussCircle.Dual.HighSpacing

/-! Assemble [C, (4.17)] from the one-row transform and the reciprocal
eighth-root estimate. The row error is paid before summation in v. -/
set_option maxHeartbeats 1500000
@[expose] public noncomputable section
namespace GaussCircle.Dual.Pair.High
open Real Finset CommonPrime MonomialSpacing

variable {T ρ U r δ : ℝ} {H q i : ℕ}

theorem Good.row_price (g : Good T ρ U r H q i) (dp : 0 < δ) :
    let V := (2:ℝ)^i
    V*(H/√(H*r*V)+log (2+r*V)) ≤ (1+2/δ)*T^δ*H*(√V/√(H*r)) := by
  intro V
  have vp : 0 < V := by unfold V; positivity
  have ht := g.ht
  have tp := g.t
  have rp := g.rp
  have hp := g.hp
  have u : r*V ≤ V := mul_le_of_le_one_left vp.le g.r1
  have l : 1 ≤ H / √(H*r*V) := by
    rw [one_le_div (by positivity)]
    apply Real.sqrt_le_iff.mpr
    rw [mul_assoc,sq]
    exact ⟨hp.le,mul_le_mul_of_nonneg_left (u.trans g.vh) hp.le⟩
  have logb : log (2+r*V) ≤ 2/δ*T^δ := by
    have e : 2+r*V ≤ T^2 := by nlinarith only [u.trans g.vt,ht]
    apply (log_le_log (by positivity) e).trans
    rw [log_pow]
    push_cast
    apply (mul_le_mul_of_nonneg_left (Real.log_le_rpow_div tp.le dp) (by norm_num : (0:ℝ) ≤ 2)).trans_eq
    ring
  have a : V*(H/√(H*r*V)) = H*(√V/√(H*r)) := by
    rw [sqrt_mul (by positivity : 0 ≤ H*r)]
    field_simp
    rw [Real.sq_sqrt vp.le]
  have main := le_mul_of_one_le_left (by positivity : 0 ≤ H/√(H*r*V))
    (Real.one_le_rpow (show 1 ≤ T by linarith) dp.le)
  have rem := logb.trans (le_mul_of_one_le_right (by positivity) l)
  apply (mul_le_mul_of_nonneg_left (add_le_add main rem) vp.le).trans_eq
  linear_combination (1+2/δ)*T^δ*a

theorem main_estimate (rs : RobertSargos) (dp : 0 < δ) :
    ∃ A : ℝ, 0 < A ∧ ∀ {T ρ U r : ℝ} {H q i : ℕ}, Good T ρ U r H q i →
      ∀ b : ℕ → ℂ, (∀ v, ‖b v‖ ≤ 1) →
      let V := (2:ℝ)^i
      let z := Z ρ U r
      let K := U*r
      ‖mainSum T z K r H q i b‖ ≤ A*T^δ*(z*K*H)*(V/√(z*K)+√V/√(H*r)) := by
  obtain ⟨C,cp,spacing⟩ := spacing_product rs (half_pos dp)
  obtain ⟨D,dpos,sieve⟩ := main_sieve
  refine ⟨D*C,by positivity,?_⟩
  intro T ρ U r H q i g b hb V z K
  have e := spacing g
  rw [add_halves] at e
  apply (sieve (q:=q) (i:=i) g.toRectangle g.hp g.rp g.small g.yp b hb).trans
  have a := mul_le_mul_of_nonneg_left e (mul_pos dpos g.hp).le
  unfold z K V
  linarith only [a]

theorem band_estimate (tr : RowTransform) (rs : RobertSargos) (dp : 0 < δ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ {T ρ U r : ℝ} {H q i : ℕ}, Good T ρ U r H q i →
      let V := (2:ℝ)^i
      let z := Z ρ U r
      let K := U*r
      bandMass T z K H q i ≤ A*T^δ*(z*K*H)*(V/√(z*K)+√V/√(H*r)) := by
  obtain ⟨A,ap,main⟩ := main_estimate rs dp
  obtain ⟨B,bp,row⟩ := tr
  let L := 4*10^12*B*(1+2/δ)
  have lp : 0 < L := by unfold L; positivity
  refine ⟨max 1 (A+L),le_max_left ..,?_⟩
  intro T ρ U r H q i g V z K
  have tp := g.t
  have rp := g.rp
  have hp := g.hp
  have zp : 0 < z := g.zp
  have kp : 0 < K := g.kp
  have vp : 0 < V := by unfold V; positivity
  let E := B*(H/√(H*r*V)+log (2+r*V))
  have ep : 0 ≤ E := by
    have l : 0 ≤ log (2+r*V) := log_nonneg (by linarith only [mul_pos rp vp])
    unfold E
    positivity
  obtain ⟨b,hb,return'⟩ := return_rows (q:=q) (i:=i) (T:=T) (r:=r) (H:=H) zp kp ep
    (fun p hp v hv => by rw [g.window_sum hp hv]; exact row g p hp v hv)
  have err : 4*10^12*z*K*V*E ≤ L*T^δ*(z*K*H)*(V/√(z*K)+√V/√(H*r)) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (by positivity : 0 ≤ V/√(z*K)))
      (by positivity : 0 ≤ L*T^δ*(z*K*H)))
    have h := mul_le_mul_of_nonneg_left (g.row_price dp)
      (by positivity : 0 ≤ 4*10^12*z*K*B)
    unfold L E V
    linarith only [h]
  apply (return'.trans (add_le_add (main g b hb) err)).trans
  rw [← add_mul,← add_mul,← add_mul]
  gcongr
  exact le_max_right ..

end GaussCircle.Dual.Pair.High
