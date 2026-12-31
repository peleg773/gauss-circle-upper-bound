module

public import GaussCircle.CubicSieveScales

/-! Apply the three-dimensional sieve to the entire dual rectangle.
The common prefix is represented by zero extension. Distinct sites
are counted with multiplicity even if their coefficient vectors agree. -/
set_option maxHeartbeats 1100000
@[expose] public noncomputable section
namespace GaussCircle.Cubic
open Finset MeasureTheory CommonPrime Smoothing

def pairRatio (T p m : ℝ) :=
  ratio45 T p m (1/(J T p m)^2) (2/(J T p m)^3)

theorem pairRatio_nonneg (T p m : ℝ) : 0 ≤ pairRatio T p m :=
  ratio45_nonneg _ _ _ _ _

variable {T p m N : ℝ} {H : ℕ}

/-- Prefix form of the cubic sieve. Its only moment assumption is the
integral over the expanded window, furnished by scaled_moment. -/
theorem prefix_rescaled {q : ℝ} (hq : 2 ≤ q) (ht : 1 ≤ T) (lo : 9/14 ≤ p)
    (mh : m ≤ m₀ p) (hh : (H:ℝ) = T^(h p m))
    (R : Dual.Rectangle T (T^p) (T^(p-m)) H) (ω : ℝ) (hn : 0 < N)
    (moment : let J := Dual.cubicLength T p m
      ∀ j : ℕ, j ∈ Icc 1 J →
        (∫ y in window (radiusConstant*T^(-lam p m)), ‖weyl J (Smoothing.rescale J (Dual.prefixWeight J j)) y‖ ^ q) ≤
          boxVol J * N * (J:ℝ)^q) :
    let J := Dual.cubicLength T p m
    let Ω := Dual.sites H (Dual.band (T^(p-m)))
    Dual.PrefixBound .three T ω Ω J
      (10*J*(H*T^(p-m))*(N*pairRatio T p m)^(1/q)) := by
  intro J Ω j hj d hd
  let P (s t : Ω) := dualTest (1/(J:ℝ)^2) (1/(J:ℝ)^3)
    (Dual.coeffs T ω s.val) (Dual.coeffs T ω t.val)
  let x (s : Ω) := point (Dual.coeffs T ω s.val)
  have ht' := R.t
  have hJ : 0 < J := (Dual.cubic_bounds ht lo mh).1
  have hL : 0 < H*T^(p-m) := by rw [hh]; positivity
  have hpop := Dual.population ht (show m ≤ p by unfold m₀ θ at mh; linarith) R
  have hcard : (Fintype.card Ω : ℝ) ≤ 3*(H*T^(p-m)) := by
    rw [Fintype.card_coe,hh,← Real.rpow_add ht',show h p m+(p-m) = 2*p-1 by unfold h; ring]
    exact hpop.2
  have hB : (Sieve.pairCount P:ℝ) / (H*T^(p-m))^2 ≤ pairRatio T p m := by
    have hp := dual_pairs (ω := ω) R.t.le R.u (show Ω ⊆ Dual.sites H (Dual.band (T^(p-m)))
      from Finset.Subset.refl _) P (fun _ _ hst => hst)
    rw [← mul_div_assoc, mul_one] at hp
    apply (div_le_div_of_nonneg_right hp (sq_nonneg _)).trans_eq
    rw [hh]
    rfl
  have hr : 0 < pairRatio T p m := by
    have hn' : 0 < (Ω.card:ℝ) := lt_of_lt_of_le (by positivity) hpop.1
    have hΩ : Nonempty Ω := Finset.card_pos.mp (Nat.cast_pos.mp hn') |>.to_subtype
    have hp : (0:ℝ) < Sieve.pairCount P := Sieve.pairCount_pos (fun i =>
      ⟨⟨0,by simp⟩,by simp⟩)
    exact lt_of_lt_of_le (div_pos hp (pow_pos hL 2)) hB
  have hw : IsCompact (window (radiusConstant*T^(-lam p m))) := isCompact_Icc
  have est := discrete_rescaled hJ hL hr hn hq
    x hcard (P := P) (fun _ _ hit => overlap_test hJ hit) hB hw
    (fun s => box_subset ht lo mh R ω s.property)
    (a := fun s => d s.val) (fun s => hd _ s.property) (moment j hj)
  have heq : (∑ s : Ω, d s.val * weyl J (Dual.prefixWeight J j) (x s)) =
      ∑ s ∈ Ω, d s * ∑ r ∈ Icc 1 j, osc (Dual.poly .three T ω s r) := by
    simp only [x, weyl_prefix T ω _ (mem_Icc.mp hj).2]
    exact sum_attach Ω (fun s => d s * ∑ r ∈ Icc 1 j, osc (Dual.poly .three T ω s r))
  rwa [heq] at est

theorem prefix_of_moment (ht : 1 ≤ T) (lo : 9/14 ≤ p) (hi : p ≤ 29/42)
    (ml : 1/2 - 9*p/56 ≤ m) (mh : m ≤ m₀ p) (hh : (H:ℝ) = T^(h p m))
    (R : Dual.Rectangle T (T^p) (T^(p-m)) H) (ω : ℝ) (hn : 0 < N)
    (moment : let J := Dual.cubicLength T p m
      ∀ b : Fin J → ℂ, (∀ k, ‖b k‖ ≤ 1) →
        (∫ y in window (radiusConstant*T^(-lam p m)), ‖weyl J b y‖ ^ qStar p m) ≤
          boxVol J * N * (J:ℝ)^(qStar p m)) :
    let J := Dual.cubicLength T p m
    let Ω := Dual.sites H (Dual.band (T^(p-m)))
    Dual.PrefixBound .three T ω Ω J
      (10*J*(H*T^(p-m))*(N*pairRatio T p m)^(1/qStar p m)) := by
  apply prefix_rescaled (by linarith [order_bound lo hi ml mh] : 2 ≤ qStar p m)
    ht lo mh hh R ω hn
  intro J j _
  exact moment _ (norm_rescale (Dual.cubic_bounds ht lo mh).1 (Dual.prefix_norm J j))

def variation : ℝ := 1+2*Real.pi*(100^4*1^4)

/-- The price of the endpoint shifts is 2HJ. The prefix term loses
only the bounded variation factor, after cancellation of J. -/
theorem raw_rows (gm : Moment) {η : ℝ} (he : 0 < η) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {T : ℝ} (b : Block T) {H : ℕ} (ω : ℝ), 4 ≤ T →
      b.H = H → 9/14 ≤ b.p → 1/2 - 9*b.p/56 ≤ b.m → b.m ≤ m₀ b.p →
      ∀ (l u : ℕ → ℕ) (a : ℕ → ℂ), (∀ i, ‖a i‖ ≤ 1) →
        (∀ i ∈ Ico H (2*H), Ico (l i) (u i) ⊆ Dual.band (T^(b.p-b.m))) →
        ‖Dual.rowSum T ω H l u a‖ ≤ 2*H*J T b.p b.m +
          variation*10*(H*T^(b.p-b.m)) *
          ((K*T^(2*η)*T^(max (-lam b.p b.m) 0))*pairRatio T b.p b.m)^(1/qStar b.p b.m) := by
  obtain ⟨K,hk,hmoment⟩ := scaled_moment gm he
  refine ⟨K,hk,?_⟩
  intro T b H ω hT hH lo ml mh l u a ha incl
  have ht : 1 ≤ T := by linarith
  have hi := (b.parameters hT).2.1
  have R := Dual.of_block b hT hH
  have ht' := R.t
  have hh : (H:ℝ) = T^(h b.p b.m) := by
    rw [← hH,h,add_comm,Real.rpow_sub R.t,Real.rpow_one,← SmallH.HT_eq b hT,
      mul_div_cancel_right₀ _ R.t.ne']
  have hj := (Dual.cubic_bounds ht lo mh).1
  have hj' : 0 < (Dual.cubicLength T b.p b.m:ℝ) := by exact_mod_cast hj
  have hk' : 0 < K := by linarith
  have hr := pairRatio_nonneg T b.p b.m
  have pref := prefix_of_moment ht lo hi ml mh hh R ω (by positivity :
    0 < K*T^(2*η)*T^(max (-lam b.p b.m) 0)) (hmoment ht lo hi ml mh)
  have est := Dual.rows_of_prefix (k := .three) R.t.le hj (by norm_num : (0:ℝ) < 100^4*1^4)
    (by positivity) (Dual.band_pos R.u) (fun _ hs => Dual.cubic_scale ht lo mh R hs)
    pref l u a ha incl
  apply est.trans_eq
  congr 1
  unfold variation
  field_simp

end GaussCircle.Cubic
