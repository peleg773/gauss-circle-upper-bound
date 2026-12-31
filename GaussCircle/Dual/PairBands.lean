module

public import GaussCircle.Dual.PairShort

/-! [C, (4.17)] implies (4.18) on the displacement dyads encountered in
the two applications on p. 25. The remaining estimate concerns only
the explicit ninth-root phase on bands with V r > 1 and V³ r > H. -/
set_option maxHeartbeats 1400000
@[expose] public noncomputable section
namespace GaussCircle.Dual.Pair
open Real Finset

variable {T z K r X : ℝ} {H q : ℕ}

/-- The second line of (4.17), multiplied by V Z K H.
V is 2^i and the last band is truncated at q-1. The two lower
cutoffs exclude the bands covered by the second derivative test. -/
def BandBound (T z K r X : ℝ) (H q : ℕ) : Prop :=
  ∀ i : ℕ, 2^i < q → 1 < (2:ℝ)^i*r → (H:ℝ) < ((2:ℝ)^i)^3*r →
    (∑ j ∈ fourierSlice q i, column T z K H j) ≤
      X*(z*K*H)*((2:ℝ)^i/√(z*K) + √((2:ℝ)^i)/√(H*r))

/-- Include the direct estimate on the small bands in (4.12). -/
theorem include_short {ρ U : ℝ} (R : Rectangle T ρ U H) (hp : 0 < (H:ℝ))
    (rp : 0 < r) (ru : r ≤ 2000*2^6) (hx : 8*10^106 ≤ X)
    (src : BandBound T (Z ρ U r) (U*r) r X H q) (i : ℕ) (hi : 2^i < q) :
    let V := (2:ℝ)^i
    let z := Z ρ U r
    let K := U*r
    (∑ j ∈ fourierSlice q i, column T z K H j) ≤
      X*(z*K*H)*(V/√(z*K) + √V/√(H*r) + shortExtra r H i) := by
  intro V z K
  have vp : 0 < V := by unfold V; positivity
  have zp : 0 < z := by have := R.u; have := R.rho; unfold z Z; positivity
  have kp : 0 < K := mul_pos R.u rp
  have xp : 0 < X := lt_of_lt_of_le (by positivity) hx
  have nn := shortExtra_nonneg r H i
  by_cases h : 1 < V*r ∧ (H:ℝ) < V^3*r
  · exact (src i hi h.1 h.2).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right nn)
      (by positivity))
  have a : V*√(V*r/H) ≤ √V/√(H*r) + shortExtra r H i := by
    by_cases l : V*r ≤ 1
    · exact (unit_slope rp hp vp l).trans (le_add_of_nonneg_right nn)
    have small : V^3*r ≤ H := le_of_not_gt (fun b => h ⟨lt_of_not_ge l,b⟩)
    have eq : shortExtra r H i = V*√(V*r/H) := ite_eq_left small
    rw [eq]
    exact le_add_of_nonneg_left (by positivity)
  apply (second_band R hp rp ru q i).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hx (by positivity : 0 ≤ z*K*H))
    (by positivity : 0 ≤ V/√(z*K) + √V/√(H*r) + shortExtra r H i))
  change (4*10^106)*(z*K*H)*(V*√(V*r/H)+√V/√(H*r)) ≤ _
  rw [show (8:ℝ)*10^106*(z*K*H) = (4*10^106)*(z*K*H)*2 by ring,
    mul_assoc ((4:ℝ)*10^106*(z*K*H)) 2]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith only [a,nn,show 0 ≤ V/√(z*K) by positivity]

theorem band_sum (zp : 0 < z) (kp : 0 < K) (hp : 0 < (H:ℝ)) (rp : 0 < r)
    (big : 2 ≤ q) (hx : 1 ≤ X)
    (src : ∀ i : ℕ, 2^i < q →
      (∑ j ∈ fourierSlice q i, column T z K H j) ≤
        X*(z*K*H)*((2:ℝ)^i/√(z*K)+√((2:ℝ)^i)/√(H*r)+shortExtra r H i)) :
    1+(∑ j ∈ range (q-1), column T z K H j)/(z*K*H) ≤
      4*X*(1+q/√(z*K)+√(q/(H*r))) := by
  let P := X*(z*K*H)/√(z*K)
  let L := X*(z*K*H)/√(H*r)
  have xp := zero_lt_one.trans_le hx
  let g := fun i => X*(z*K*H)*shortExtra r H i
  have b := aggregate_columns big (column T z K H) g
    (by unfold P; positivity : 0 ≤ P) (by unfold L; positivity : 0 ≤ L)
    (fun i hi => (src i hi).trans_eq (by unfold P L g; ring))
  have gb (I : Finset ℕ) : (∑ i ∈ I, g i) ≤ X*(z*K*H)*2 := by
    unfold g
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (shortExtra_sum rp hp I) (by positivity)
  have b' := b.trans (add_le_add le_rfl (gb _))
  apply (add_le_add le_rfl (div_le_div_of_nonneg_right b'
    (by positivity : 0 ≤ z*K*H))).trans
  have eq : (2*P*q + 4*L*√q + X*(z*K*H)*2)/(z*K*H) =
      2*X*(q/√(z*K)) + 4*X*√(q/(H*r)) + X*2 := by
    unfold P L
    rw [Real.sqrt_div (by positivity)]
    field_simp
  rw [eq]
  linarith only [hx,show 0 ≤ X*(q/√(z*K)) by positivity]

/-- The Fourier input, with no pair-count inequality among its conclusions.
All scales here are fixed before choosing the frequency band. -/
def FrequencyBands : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ A L : ℝ, 1 ≤ A ∧ 1 ≤ L ∧
    ∀ T : ℝ, 4 ≤ T → L ≤ T → ∀ (b : Block T) (H : ℕ), b.H = H →
      0.6255 ≤ b.p → b.p ≤ 9/14 → 1/12 ≤ h b.p b.m →
      let U := T^(b.p-b.m)
      let ρ := T^b.p
      let J := sixthLength T b.p b.m
      let v := width ρ U J 5
      ∀ i ∈ displacementDyads U,
        let r := (2:ℝ)^i
        let q := Q cut ρ U v r
        1 ≤ G*Z ρ U r → r ≤ (2000*2^6)*width ρ U J 6 →
        2 ≤ q → (q:ℝ)/(H*r) ≤ T^(-(1/1000):ℝ) →
        BandBound T (Z ρ U r) (U*r) r (A*T^δ) H q

theorem small_eventually :
    ∃ L : ℝ, ∀ T : ℝ, L ≤ T → G*T^(-(1/1000):ℝ) ≤ thinRatio := by
  have h := tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/1000)
  have h' := h.const_mul G
  rw [mul_zero] at h'
  exact Filter.eventually_atTop.1 (h'.eventually (ge_mem_nhds
    (by unfold thinRatio; positivity : 0 < thinRatio)))

theorem nonzero_of_bands (src : FrequencyBands) : NonzeroDyads := by
  intro δ hd
  obtain ⟨A,L,ha,hl,est⟩ := src δ hd
  obtain ⟨M,small⟩ := small_eventually
  have cp := cost_pos
  have ap := zero_lt_one.trans_le ha
  let B := max A (8*10^106)
  have ab : A ≤ B := le_max_left ..
  have bp := ap.trans_le ab
  refine ⟨4*cost*B,cut,max L M,by positivity,cut_pos,by norm_num [cut,shiftConst],
    hl.trans (le_max_left ..),?_⟩
  intro T ht hL b H hh lo hi ml U ρ J v i hi' r q _ zlow ru big qc ratio qr
  have hb : 1 ≤ T := by linarith
  have R : Rectangle T ρ U H := of_block b ht hh
  have S : Scales T ρ U J H := scales hb (block_height b ht hh) lo hi ml (b.parameters ht).1
  have tp := R.t
  have up := R.u
  have hp := S.hp
  have hr := R.rho
  have rp : 0 < r := zpow_pos (by norm_num) _
  have zp : 0 < Z ρ U r := by unfold Z; positivity
  have sm : v/r ≤ thinRatio := ratio.trans (small T ((le_max_right ..).trans hL))
  have kb := est T ht ((le_max_left ..).trans hL) b H hh lo hi ml i hi' zlow ru big qr
  have hs : BandBound T (Z ρ U r) (U*r) r (B*T^δ) H q := by
    intro l hl x y
    apply (kb l hl x y).trans
    gcongr
  have rb : r ≤ 2000*2^6 := ru.trans (mul_le_of_le_one_right (by norm_num) S.a)
  have xb : 8*10^106 ≤ B*T^δ :=
    (le_max_right ..).trans (le_mul_of_one_le_right bp.le (Real.one_le_rpow hb hd.le))
  have hm := band_sum zp (mul_pos up rp) hp rp big
    (by linarith only [xb] : 1 ≤ B*T^δ) (include_short R hp rp rb xb hs)
  have count := dyad_columns R S rp ru sm q rfl big qc
  have res := (div_le_iff₀ (mul_pos hp up)).mp
    (count.trans (mul_le_mul_of_nonneg_left hm cp.le))
  exact res.trans_eq (by ring)

end GaussCircle.Dual.Pair
