module

public import GaussCircle.Dual.LongSum
public import GaussCircle.Dual.LongSavings
public import GaussCircle.Dual.PlainOrdinate
public import GaussCircle.Dual.PlainBand

/-! The displacement dyads at ξ + 9/5000, including both cutoff regimes. -/
set_option maxHeartbeats 1500000
@[expose] public noncomputable section
namespace GaussCircle.Dual.Longer
open Pair Real Finset

/-- Uniform bound on one displacement dyad. The Fourier band cost is
absorbed by the longer shift. The only remaining losses are logarithmic. -/
theorem dyads {δ : ℝ} (dp : 0 < δ) :
    ∃ K L : ℝ, 0 < K ∧ 1 ≤ L ∧
    ∀ T : ℝ, 4 ≤ T → L ≤ T → ∀ (b : Block T) (H : ℕ), b.H = H →
      0.6255 ≤ b.p → b.p ≤ 9/14 → 1/12 ≤ h b.p b.m →
      let U := T^(b.p-b.m)
      let J := longLength T b.p b.m
      ∀ r : ℝ, 0 < r →
        ((dyad J H T U 0 r).card:ℝ) ≤ K*(H*U)*T^(δ+δ) := by
  obtain ⟨C,cp,ordinates⟩ := High.plain_y
  obtain ⟨A,ap,high⟩ := High.plain_band cp (by norm_num : (0:ℝ) < 10^18) dp
  let B := max A (8*10^106)
  have ab : A ≤ B := le_max_left ..
  have bp := ap.trans ab
  have bp' := zero_lt_one.trans_le bp
  obtain ⟨M,small⟩ := small_eventually
  obtain ⟨N,shorter⟩ := High.short_eventually
  let L := max (largeCutoff+1) (max M N)
  let K := max (10^100) (Pair.cost*(1+logCost δ*B))
  have lp : 1 ≤ L := le_trans (by rw [le_add_iff_nonneg_left]; unfold largeCutoff; positivity : (1:ℝ) ≤ largeCutoff+1)
    (le_max_left ..)
  have kp : 0 < K := lt_of_lt_of_le (by positivity) (le_max_left ..)
  refine ⟨K,L,kp,lp,?_⟩
  intro T ht hl b H hh lo hi ml U J r rp
  have hb : 1 ≤ T := by linarith
  let ρ := T^b.p
  let v := width ρ U J 5
  have mh := (b.parameters ht).1
  have R : Rectangle T ρ U H := of_block b ht hh
  have height := block_height b ht hh
  have S : Scales T ρ U J H := scales hb height lo hi ml mh
  have up := R.u
  have hp := S.hp
  have tp := R.t
  have hr := R.rho
  by_cases occ : (dyad J H T U 0 r).Nonempty
  case neg =>
    rw [not_nonempty_iff_eq_empty.mp occ,card_empty,Nat.cast_zero]
    positivity
  have big : largeCutoff < T := lt_of_lt_of_le (lt_add_one _) ((le_max_left ..).trans hl)
  obtain ⟨zlow,ru⟩ := occupied R S (thin hb lo mh big) occ
  have cut1 : cut ≤ 1 := by norm_num [cut,shiftConst]
  have aux := (le_max_right (largeCutoff+1) (max M N)).trans hl
  have sm : v/r ≤ thinRatio := by
    have h := (ratios hb height lo mh cut_pos cut1 rp zlow).1
    apply le_trans _ (h.trans (small T ((le_max_left ..).trans aux)))
    exact div_le_div_of_nonneg_right (smaller hb lo mh 5) rp.le
  have bal : Balance ρ U v H := guards hb height lo mh
  let q := Q cut ρ U v r
  by_cases q2 : 2 ≤ q
  case neg =>
    apply (tiny_cutoff R S rp ru sm bal (lt_of_not_ge q2)).trans
    exact (mul_le_mul_of_nonneg_right (le_max_left ..) (mul_pos hp up).le).trans
      (le_mul_of_one_le_right (by positivity : 0 ≤ K*(H*U)) (Real.one_le_rpow hb (add_nonneg dp.le dp.le)))
  have vp : 0 < v := by have := zero_lt_one.trans_le S.jp; unfold v width; positivity
  have zpos : 0 < Z ρ U r := by unfold Z; positivity
  have Kpos := mul_pos up rp
  obtain ⟨guard,_,qh'⟩ := cutoff_bounds bal hp hr up vp.le rp cut_pos cut1
  have qh : (q:ℝ) ≤ H*r := (div_le_one (mul_pos hp rp)).mp (by
    have h := (Real.sqrt_le_iff.mp qh').2
    rwa [one_pow] at h)
  have rb : r ≤ 2000*2^6 := ru.trans (mul_le_of_le_one_right (by norm_num) S.a)
  have sr : 8*10^7*r ≤ 1 := by
    have w : width ρ U J 6 ≤ T^(-(1/100):ℝ) := by
      apply (width_le R.t b.p b.m 6).trans
      apply Real.rpow_le_rpow_of_exponent_le hb
      push_cast
      unfold ξL
      linarith
    apply le_trans _ (shorter T ((le_max_right ..).trans aux))
    exact mul_le_mul_of_nonneg_left
      (ru.trans (mul_le_mul_of_nonneg_left w (by norm_num))) (by norm_num)
  have qt : (q:ℝ) ≤ T := qh.trans ((mul_le_mul_of_nonneg_left
    (show r ≤ U from (show r ≤ 1 by linarith only [sr]).trans
      (Real.one_le_rpow hb (by linarith))) hp.le).trans S.size)
  have h1 : 1 ≤ (H:ℝ) := by exact_mod_cast (show 1 ≤ H from Nat.cast_pos.mp hp)
  have ut := (le_mul_of_one_le_left up.le h1).trans S.size
  have rt : ρ ≤ T := Real.rpow_le_self_of_one_le hb (by linarith)
  have bands (i : ℕ) (iv : 2^i < q) :
      High.bandMass T (Z ρ U r) (U*r) H q i ≤ B*T^δ*(Z ρ U r*(U*r)*H) := by
    by_cases g : 1 < (2:ℝ)^i*r ∧ (H:ℝ) < ((2:ℝ)^i)^3*r
    · have good : High.Good T ρ U r H q i :=
        ⟨R,ht,hp,S.hu,ut,rt,rp,sr,g.1,g.2,iv,qh⟩
      have f : 0 ≤ scale ρ U v r := by unfold scale; positivity
      have sc : (q:ℝ) ≤ scale ρ U v r := (Nat.floor_le (mul_nonneg cut_pos.le f)).trans
        (mul_le_of_le_one_left f cut1)
      have V : (2:ℝ)^i ≤ q := by exact_mod_cast iv.le
      obtain ⟨x,y⟩ := savings hb lo hi mh height rp (by positivity) ru (V.trans sc)
      exact (high good (ordinates good) x y).trans (by gcongr)
    · apply (short R hp rp rb qh iv g).trans
      exact mul_le_mul_of_nonneg_right ((le_max_right ..).trans
        (le_mul_of_one_le_right bp'.le (Real.one_le_rpow hb dp.le))) (by positivity)
  have cs := column_sum hb dp bp hp zpos Kpos q2 qt bands
  have res := (div_le_iff₀ (mul_pos hp up)).mp ((dyad_columns R S rp ru sm q rfl q2 guard).trans
    (mul_le_mul_of_nonneg_left cs cost_pos.le))
  apply res.trans
  rw [← mul_assoc Pair.cost, mul_right_comm (Pair.cost * _)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right ..)
    (by positivity)) (by positivity)

end GaussCircle.Dual.Longer
