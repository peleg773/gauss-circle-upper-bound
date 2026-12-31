module

public import GaussCircle.Dual.PairHarmonic

/-! Direct estimation of the short Fourier bands. -/
set_option maxHeartbeats 1200000
@[expose] public noncomputable section
namespace GaussCircle.Dual.Pair
open Real Finset CommonPrime

variable {T ρ U r V : ℝ} {H q i j : ℕ}

theorem column_harmonic (R : Rectangle T ρ U H) (hp : 0 < (H:ℝ))
    (rp : 0 < r) (ru : r ≤ 2000*2^6) (vp : 0 < V)
    (vl : V ≤ ((j+1:ℕ):ℝ)) (vu : ((j+1:ℕ):ℝ) ≤ 2*V) :
    let z := Z ρ U r
    let K := U*r
    column T z K H j ≤ (2*10^12)*z*K * (10^94*(H*√(V*r/H)+(√(V*r/H))⁻¹)) := by
  intro z K
  let N := (Ioc (0:ℤ) ⌊10^12*z⌋).filter (fun n : ℤ => z/10^6 ≤ (n:ℝ))
  let P := (Ioc (0:ℤ) ⌊2*K⌋).filter (fun k : ℤ => K ≤ (k:ℝ))
  let B := 10^94*(H*√(V*r/H)+(√(V*r/H))⁻¹)
  have zp : 0 < z := by have := R.u; have := R.rho; unfold z Z; positivity
  have kp := mul_pos R.u rp
  have size : (N.card:ℝ)*P.card ≤ (2*10^12)*z*K := by
    simpa only [windowBox,card_product,Nat.card_Ico,show 2*1-1=1 by rfl,
      Nat.cast_mul,Nat.cast_one,mul_one] using windowBox_card zp kp 1
  change ‖∑ a ∈ N ×ˢ (P ×ˢ Ico H (2*H)), osc (((j+1:ℕ):ℝ)*predicted T a)‖ ≤ _
  simp only [sum_product]
  apply (norm_sum_le ..).trans
  apply le_trans (b := ∑ _n ∈ N, ∑ _k ∈ P, B)
  · refine sum_le_sum fun n hn => (norm_sum_le ..).trans (sum_le_sum fun k hk => ?_)
    obtain ⟨nm,nl⟩ := mem_filter.mp hn
    obtain ⟨km,kl⟩ := mem_filter.mp hk
    have w : InWindow T ρ U r k n H :=
      ⟨R,hp,rp,ru,nl,Int.le_floor.mp (mem_Ioc.mp nm).2,kl,Int.le_floor.mp (mem_Ioc.mp km).2⟩
    exact w.harmonic vp vl vu
  · rw [sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right size (by unfold B; positivity)

theorem fourierSlice_card (q i : ℕ) : ((fourierSlice q i).card:ℝ) ≤ 2*(2:ℝ)^i := by
  have sub : fourierSlice q i ⊆ range (2*2^i) := by
    intro j hj
    have h := (mem_fourierSlice.mp hj).2.2
    rw [pow_succ'] at h
    exact mem_range.mpr (by omega)
  have h := card_le_card sub
  rw [card_range] at h
  exact_mod_cast h

theorem second_band (R : Rectangle T ρ U H) (hp : 0 < (H:ℝ))
    (rp : 0 < r) (ru : r ≤ 2000*2^6) (q i : ℕ) :
    let z := Z ρ U r
    let K := U*r
    let V := (2:ℝ)^i
    (∑ j ∈ fourierSlice q i, column T z K H j) ≤
      (4*10^106)*(z*K*H)*(V*√(V*r/H)+√V/√(H*r)) := by
  intro z K V
  have vp : 0 < V := by unfold V; positivity
  have zp : 0 < z := by have := R.u; have := R.rho; unfold z Z; positivity
  have kp : 0 < K := mul_pos R.u rp
  let B := (2*10^12)*z*K * (10^94*(H*√(V*r/H)+(√(V*r/H))⁻¹))
  have col (j : ℕ) (hj : j ∈ fourierSlice q i) : column T z K H j ≤ B := by
    obtain ⟨_,l,u⟩ := mem_fourierSlice.mp hj
    rw [pow_succ'] at u
    exact column_harmonic R hp rp ru vp (by unfold V; exact_mod_cast l)
      (by unfold V; exact_mod_cast u.le)
  have eq : V*(√(V*r/H))⁻¹ = H*(√V/√(H*r)) := by
    rw [Real.sqrt_div (by positivity),Real.sqrt_mul vp.le,Real.sqrt_mul hp.le]
    field_simp
    simp only [sq_sqrt vp.le,sq_sqrt hp.le]
  apply (sum_le_sum col).trans
  rw [sum_const,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right (fourierSlice_card q i) (by unfold B; positivity : 0 ≤ B)).trans_eq
  change 2*V*B = _
  unfold B
  linear_combination 4*10^106*z*K*eq

end GaussCircle.Dual.Pair
