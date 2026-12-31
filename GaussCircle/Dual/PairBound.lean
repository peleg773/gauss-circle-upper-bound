module

public import GaussCircle.Dual.PairOccupied

/-! Reduction of the ordered pair count on p. 25 to the nonzero-winding
large-cutoff estimate in [C, (4.10)–(4.18)]. -/

set_option maxHeartbeats 1000000
@[expose] public noncomputable section
namespace GaussCircle.Dual.Pair
open Finset

variable {T p m ρ U r c ω : ℝ} {H J : ℕ}

/-- The two small ratios required before the Fourier cutoff and
transformation. In particular, q ≥ 2 entails H r ≥ 2 T^(1/1000). -/
theorem ratios (ht : 1 ≤ T) (hh : (H:ℝ) = T^(h p m)) (lo : 0.6255 ≤ p)
    (mh : m ≤ 1/2) (cp : 0 < c) (cu : c ≤ 1) (rp : 0 < r)
    (low : 1 ≤ G*Z (T^p) (T^(p-m)) r) :
    let U := T^(p-m)
    let v := width (T^p) U (sixthLength T p m) 5
    v/r ≤ G*T^(-(1/1000):ℝ) ∧ (Q c (T^p) U v r:ℝ)/(H*r) ≤ T^(-(1/1000):ℝ) := by
  intro U v
  have tp : 0 < T := by linarith
  have up : 0 < U := by unfold U; positivity
  have hp : 0 < (H:ℝ) := by rw [hh]; positivity
  have ju := (sixth_bounds ht lo mh).2.1
  have jp := (show 0 < T^(ξ p-m) by positivity).trans_le ju
  have vp : 0 < v := by unfold v width; positivity
  constructor
  · apply (le_mul_of_one_le_right (div_pos vp rp).le low).trans
    rw [show v/r*(G*Z (T^p) (T^(p-m)) r) = G*(T^(p-m)/(sixthLength T p m:ℝ)^5) by
      unfold v width U Z; field_simp]
    apply mul_le_mul_of_nonneg_left _ (by unfold G; positivity)
    apply (div_le_div_of_nonneg_left (by positivity : 0 ≤ T^(p-m))
      (by positivity) (pow_le_pow_left₀ (by positivity) ju 5)).trans
    rw [← Real.rpow_mul_natCast tp.le,← Real.rpow_sub tp]
    apply Real.rpow_le_rpow_of_exponent_le ht
    push_cast
    unfold ξ
    linarith
  · have sp : 0 < scale (T^p) U v r := by unfold scale; positivity
    have qle : (Q c (T^p) U v r:ℝ) ≤ c*scale (T^p) U v r := Nat.floor_le (by positivity)
    rw [div_le_iff₀ (by positivity)]
    apply (qle.trans (mul_le_of_le_one_left sp.le cu)).trans
    unfold scale
    rw [div_le_iff₀ (by positivity)]
    have vb : v ≤ T^(4*p-5*ξ p) := by
      apply (width_le tp p m 5).trans_eq
      congr 1
      push_cast
      ring
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left vb
      (by positivity : 0 ≤ T^p)) rp.le).trans
    rw [show T^(-(1/1000):ℝ)*((H:ℝ)*r)*U^3 =
      T^(-(1/1000):ℝ)*H*U^3*r by ring]
    apply mul_le_mul_of_nonneg_right _ rp.le
    unfold U
    rw [hh,← Real.rpow_mul_natCast tp.le,← Real.rpow_add tp,← Real.rpow_add tp,
      ← Real.rpow_add tp]
    apply Real.rpow_le_rpow_of_exponent_le ht
    push_cast
    unfold h ξ
    linarith

/-- The only Fourier input here. Each occupied dyad includes both
orientations. The first three Taylor coordinates and the phase shift play
no role. The estimate is only needed above an arbitrary fixed threshold. -/
def NonzeroDyads : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ K c L : ℝ, 0 < K ∧ 0 < c ∧ c ≤ 1 ∧ 1 ≤ L ∧
    ∀ T : ℝ, 4 ≤ T → L ≤ T → ∀ (b : Block T) (H : ℕ), b.H = H →
      0.6255 ≤ b.p → b.p ≤ 9/14 → 1/12 ≤ h b.p b.m →
      let U := T^(b.p-b.m)
      let ρ := T^b.p
      let J := sixthLength T b.p b.m
      let v := width ρ U J 5
      ∀ i ∈ displacementDyads U,
        let r := (2:ℝ)^i
        let q := Q c ρ U v r
        (dyad J H T U 0 r).Nonempty →
        1 ≤ G*Z ρ U r → r ≤ (2000*2^6)*width ρ U J 6 →
        2 ≤ q → (q:ℝ)*(H*v^2/r) ≤ c →
        v/r ≤ G*T^(-(1/1000):ℝ) → (q:ℝ)/(H*r) ≤ T^(-(1/1000):ℝ) →
        ((dyad J H T U 0 r).card:ℝ) ≤
          K*(H*U)*T^δ*(1+q/Real.sqrt (Z ρ U r*(U*r))+Real.sqrt (q/(H*r)))

theorem pairs_omega (T ω : ℝ) (J : ℕ) (Ω : Finset (ℕ × ℕ)) :
    pairs J T ω Ω = pairs J T 0 Ω := by
  rfl

def logCost (δ : ℝ) := 3+1/(δ*Real.log 2)

theorem logCost_pos {δ : ℝ} (d : 0 < δ) : 0 < logCost δ := by
  have := Real.log_pos (by norm_num : (1:ℝ)<2)
  unfold logCost
  positivity

theorem dyad_sum {δ K : ℝ} (d : 0 < δ) (kp : 0 < K)
    (R : Rectangle T ρ U H) (S : Scales T ρ U J H) (hu : 1 ≤ U)
    (small : U/(J:ℝ)^5 ≤ 1/200)
    (bound : ∀ i ∈ displacementDyads U,
      ((dyad J H T U 0 ((2:ℝ)^i)).card:ℝ) ≤ K*(H*U)*T^δ*3) :
    ((nonzero J T 0 (sites H (band U))).card:ℝ) ≤
      (3*logCost δ*K)*(H*U)*T^(δ+δ) := by
  have hp : (1:ℝ) ≤ H := by exact_mod_cast (show 1 ≤ H from Nat.cast_pos.mp S.hp)
  have up := R.u
  have tp := R.t
  have ut := (le_mul_of_one_le_left up.le hp).trans S.size
  apply (cover R S small 0).trans
  calc
    _ ≤ ∑ _ ∈ displacementDyads U, K*(H*U)*T^δ*3 := sum_le_sum bound
    _ = ((displacementDyads U).card:ℝ)*(K*(H*U)*T^δ*3) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ (logCost δ*T^δ)*(K*(H*U)*T^δ*3) :=
      mul_le_mul_of_nonneg_right (dyad_population hu ut d) (by positivity)
    _ = _ := by rw [Real.rpow_add tp]; ring

theorem nonzero_count (src : NonzeroDyads) (η : ℝ) (he : 0 < η) :
    ∃ A : ℝ, 0 < A ∧ ∀ T : ℝ, 4 ≤ T → ∀ (b : Block T) (H : ℕ),
      b.H = H → 0.6255 ≤ b.p → b.p ≤ 9/14 → 1/12 ≤ h b.p b.m →
      let J := sixthLength T b.p b.m
      let U := T^(b.p-b.m)
      ((nonzero J T 0 (sites H (band U))).card:ℝ) ≤ A*(H*U)*T^η := by
  classical
  let δ := η/2
  have d : 0 < δ := half_pos he
  obtain ⟨K,c,L,kp,cp,cu,lp,estimate⟩ := src δ d
  let L' := max L (threshold c)
  have logp := logCost_pos d
  have pos : 0 < 3*logCost δ*K := by positivity
  refine ⟨max (3*logCost δ*K) (9*L'),pos.trans_le (le_max_left ..),?_⟩
  intro T ht b H hh lo hi ml J U
  let ρ := T^b.p
  let v := width ρ U J 5
  have ht' : 1 ≤ T := by linarith
  have mh := (b.parameters ht).1
  have hu : 1 ≤ U := Real.one_le_rpow ht' (by linarith)
  have R := of_block b ht hh
  have tp := R.t
  have up : 0 < U := R.u
  have rp : 0 < ρ := R.rho
  have height := block_height b ht hh
  have S : Scales T ρ U J H := scales ht' height lo hi ml mh
  by_cases small : T ≤ L'
  · have sub : (nonzero J T 0 (sites H (band U))).card ≤ pairs J T 0 (sites H (band U)) := by
      rw [← ordered_card]
      exact card_le_card (filter_subset _ _)
    apply ((Nat.cast_le.mpr sub).trans (trivial_count ht' he.le hu S.size small)).trans
    gcongr
    exact le_max_right ..
  have big : threshold c < T := (le_max_right ..).trans_lt (lt_of_not_ge small)
  have low : L ≤ T := (le_max_left ..).trans (le_of_not_ge small)
  have thin : U/(J:ℝ)^5 ≤ 1/200 := freq_small ht' lo mh ((le_max_left ..).trans_lt big)
  have B : Balance ρ U v H := balance ht' height lo mh
  have vp : 0 ≤ v := by unfold v width; positivity
  have bound (i) (hi' : i ∈ displacementDyads U) :
      ((dyad J H T U 0 ((2:ℝ)^i)).card:ℝ) ≤ K*(H*U)*T^δ*3 := by
    let r := (2:ℝ)^i
    have rpos : 0 < r := zpow_pos (by norm_num) _
    by_cases ne : (dyad J H T U 0 r).Nonempty
    · obtain ⟨zlow,ru⟩ := occupied R S thin ne
      have q2 := occupied_Q ht' lo mh R S cp big ne
      obtain ⟨qc,first,second⟩ := cutoff_bounds B S.hp rp up vp rpos cp cu
      obtain ⟨ratio₁,ratio₂⟩ := ratios ht' height lo mh cp cu rpos zlow
      have result := estimate T ht low b H hh lo hi ml i hi' ne zlow ru q2 qc ratio₁ ratio₂
      apply result.trans
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (add_le_add (add_le_add le_rfl first) second).trans (by norm_num)
    · change ((dyad J H T U 0 r).card:ℝ) ≤ _
      rw [not_nonempty_iff_eq_empty.mp ne,card_empty,Nat.cast_zero]
      positivity
  apply (dyad_sum d kp R S hu thin bound).trans
  rw [show δ+δ=η by unfold δ; ring]
  gcongr
  exact le_max_left ..

/-- The count of the original ordered pairs from p. 25. No restriction
on ω is needed. Both the Wang and the two-interval branches are included. -/
theorem arithmetic_pairs (src : NonzeroDyads) :
    ∀ η : ℝ, 0 < η → ∃ A : ℝ, 0 < A ∧
    ∀ T : ℝ, 4 ≤ T → ∀ (b : Block T) (H : ℕ), b.H = H →
      0.6255 ≤ b.p → b.p ≤ 9/14 → 1/12 ≤ h b.p b.m →
      ∀ ω : ℝ, (pairs (sixthLength T b.p b.m) T ω (sites H (band (T^(b.p-b.m)))) : ℝ) ≤
        A*T^(2*b.p-1+η) := by
  intro η he
  obtain ⟨C,cp,hz⟩ := zero_count he
  obtain ⟨D,dp,hn⟩ := nonzero_count src η he
  refine ⟨C+D,by positivity,?_⟩
  intro T ht b H hh lo hi ml ω
  have ht' : 1 ≤ T := by linarith
  have mh := (b.parameters ht).1
  have R := of_block b ht hh
  have height := block_height b ht hh
  have S := scales ht' height lo hi ml mh
  have hu : 1 ≤ T^(b.p-b.m) := Real.one_le_rpow ht' (by linarith)
  rw [pairs_omega,split,Nat.cast_add]
  apply (add_le_add (hz ht' hu R S) (hn T ht b H hh lo hi ml)).trans_eq
  rw [mass R.t height,Real.rpow_add R.t (2*b.p-1)]
  ring

end GaussCircle.Dual.Pair
