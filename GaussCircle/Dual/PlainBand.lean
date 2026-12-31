module

public import GaussCircle.Dual.HighTransfer

/-! A high-band estimate when the coarser ordinate count fits both
terms of the abscissa spacing bound. -/
set_option maxHeartbeats 1500000
@[expose] public noncomputable section
namespace GaussCircle.Dual.Pair.High
open Real Finset CommonPrime MonomialSpacing

private theorem sqrt_counts {N Y W F T C B δ : ℝ}
    (np : 0 < N) (yp : 0 < Y) (fp : 0 < F) (tp : 0 < T)
    (cp : 0 < C) (bp : 0 < B) (wn : W ≤ B*N) (wy : W ≤ B*Y) :
    √(F*T^δ*(N+N^2/Y))*√(C*W) ≤ √(2*F*C*B)*T^(δ/2)*N := by
  have counts : (N+N^2/Y)*W ≤ 2*B*N^2 := by
    rw [add_mul]
    calc
      _ ≤ N*(B*N) + N^2/Y*(B*Y) := by gcongr
      _ = _ := by field_simp; ring
  rw [← Real.sqrt_mul (by positivity)]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  have power : (T^(δ/2))^2 = T^δ := by rw [sq,← Real.rpow_add tp,add_halves]
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),power]
  linear_combination F*T^δ*C*counts

theorem plain_band {C B δ : ℝ} (cp : 0 < C) (bp : 0 < B) (dp : 0 < δ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ {T ρ U r : ℝ} {H q i : ℕ}, Good T ρ U r H q i →
      let V := (2:ℝ)^i
      let z := Z ρ U r
      let K := U*r
      (By r V 1 (H*r*V) (sites q i r):ℝ) ≤ C*r^2*V^3 →
      r^2*V^3 ≤ B*(z*K) →
      r^2*V^2 ≤ B*(H*r) →
      bandMass T z K H q i ≤ A*T^δ*(z*K*H) := by
  obtain ⟨D,dpos,sieve⟩ := main_sieve
  obtain ⟨R,rpos,row⟩ := row_transform
  let M := D*(3/(δ/2))*√(2*xCost δ*C*B)
  let L := 4*10^12*R*(1+2/δ)
  refine ⟨max 1 (M+L),le_max_left ..,?_⟩
  intro T ρ U r H q i g V z K count hn hy
  have tp := g.t
  have rp := g.rp
  have hp := g.hp
  have zp : 0 < z := g.zp
  have kp : 0 < K := g.kp
  have vp : 0 < V := by unfold V; positivity
  let E := R*(H/√(H*r*V)+log (2+r*V))
  have ep : 0 ≤ E := by
    have l : 0 ≤ log (2+r*V) := log_nonneg (by linarith only [mul_pos rp vp])
    unfold E
    positivity
  obtain ⟨b,hb,return'⟩ := return_rows (q:=q) (i:=i) (T:=T) (r:=r) (H:=H) zp kp ep
    (fun p hp v hv => by rw [g.window_sum hp hv]; exact row g p hp v hv)
  have main : ‖mainSum T z K r H q i b‖ ≤ M*T^δ*(z*K*H) := by
    have xp : 0 < xCost δ := by unfold xCost; positivity
    have wy : r^2*V^3 ≤ B*(H*r*V) := by
      linear_combination V*hy
    rw [mul_assoc C] at count
    have prod := (mul_le_mul (sqrt_le_sqrt (g.count_x dp)) (sqrt_le_sqrt count)
      (by positivity) (by positivity)).trans
      (sqrt_counts (δ:=δ) (mul_pos zp kp) (by positivity) xp tp cp bp hn wy)
    apply (sieve (q:=q) (i:=i) g.toRectangle hp rp g.small g.yp b hb).trans
    rw [mul_assoc (D * _ * _)]
    apply (mul_le_mul (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (g.site_log (half_pos dp)) dpos.le) hp.le)
      prod (by positivity) (by positivity)).trans_eq
    unfold M
    rw [show T^δ = T^(δ/2)*T^(δ/2) by rw [← Real.rpow_add tp,add_halves]]
    ring
  have err : 4*10^12*z*K*V*E ≤ L*T^δ*(z*K*H) := by
    have vh : V ≤ H*r := (show (2:ℝ)^i ≤ q by exact_mod_cast g.vq.le).trans g.qh
    have price := (g.row_price dp).trans (mul_le_of_le_one_right (by positivity)
      ((div_le_one (by positivity)).mpr (sqrt_le_sqrt vh)))
    unfold L E V
    linear_combination 4*10^12*z*K*R*price
  apply (return'.trans (add_le_add main err)).trans
  rw [← add_mul,← add_mul]
  gcongr
  exact le_max_right ..

end GaussCircle.Dual.Pair.High
