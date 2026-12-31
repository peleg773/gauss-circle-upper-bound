/-
Adapted from Marcin Bartosiak's gauss-circle-23-74 (Apache-2.0).
Modified imports, namespaces and statements. See PairProvenance.md.
-/
module

public import GaussCircle.Dual.PairScales
public import GaussCircle.Dual.PairCounting

set_option maxHeartbeats 1000000
@[expose] public noncomputable section
namespace GaussCircle.Dual.Pair
open Finset

variable {T ρ U ω : ℝ} {H J : ℕ}

theorem zero_localization (R : Rectangle T ρ U H) (hp : 0 < (H:ℝ)) (hU : (H:ℝ) ≤ U)
    (jp : 0 < (J:ℝ)) (ju : (J:ℝ) ≤ 2*U)
    (thin : 2*E*J*width ρ U J 5 < 1) (z : OrderedPair)
    (hz : z ∈ zero J T ω (sites H (band U))) (ne : z.1 ≠ z.2) :
    let v := width ρ U J 5
    harmonicShift z ≠ 0 ∧ displacement z ≠ 0 ∧ |(displacement z:ℝ)| ≤ A*U*v ∧
      |(remainder z:ℝ)| ≤ 2*E*((H:ℝ)*J*v)+F*(H*U*v^2) := by
  classical
  intro v
  obtain ⟨paired,four⟩ := mem_filter.mp hz
  obtain ⟨mem,cl⟩ := mem_filter.mp paired
  obtain ⟨hs,ht⟩ := mem_product.mp mem
  have up := R.u
  have rp := R.rho
  have ep : 0 ≤ E := by unfold E; positivity
  have vp : 0 ≤ v := by unfold v width; positivity
  have hl : (H:ℝ) ≤ z.1.1 := by exact_mod_cast (mem_Ico.mp (mem_product.mp hs).1).1
  have hu : (z.1.1:ℝ) ≤ 2*H := by exact_mod_cast (mem_Ico.mp (mem_product.mp hs).1).2.le
  obtain ⟨ql,qu⟩ := band_bounds up (mem_product.mp hs).2
  obtain ⟨pl,pu⟩ := band_bounds up (mem_product.mp ht).2
  let q := (z.1.2:ℝ)
  let p := (z.2.2:ℝ)
  let h := (z.1.1:ℝ)
  let k := p-q
  let w := (z.2.1:ℝ)-h
  let r := p/q
  have qp : 0 < q := (div_pos up (by norm_num : (0:ℝ)<100)).trans_le ql
  have pp : 0 < p := (div_pos up (by norm_num : (0:ℝ)<100)).trans_le pl
  have r₀ : 0 ≤ r := div_nonneg pp.le qp.le
  have r₂ : r ≤ 200 := (div_le_iff₀ qp).mpr (by dsimp [p,q]; linarith only [pu,ql])
  have rat : k=q*(r-1) := by dsimp [k,r]; field_simp
  have four' := fourth_test (J:=J) (T:=T) (ω:=ω) (s:=z.1) (t:=z.2) four
  have bound : |k| ≤ A*U*v := displacement_bound R hs ht jp ju 4 four' (fifth_sixth cl).1
  have estimate := nonlinear_shift R hs ht jp four'
  have err : |w-h*(r^7-1)| ≤ E*H*J*v/U := by
    rw [show w-h*(r^7-1)=(z.2.1:ℝ)-h*r^7 by dsimp only [w]; ring]
    exact estimate
  have rem := shift_remainder up hp jp.le vp (by unfold A; positivity) ep ql qu hl hu r₀ r₂ rat bound err
  have axes := shift_axes up hp jp.le vp ep hU qp qu hl r₀ r₂ rat err
  have ki : (displacement z:ℝ)=k := by simp [displacement,k,p,q]
  have wi : (harmonicShift z:ℝ)=w := by simp [harmonicShift,w,h]
  have short (i : ℤ) (hi : |(i:ℝ)| < 1) : i = 0 := by
    have h' : |i| < 1 := by exact_mod_cast hi
    rw [abs_lt] at h'
    omega
  have diff : harmonicShift z ≠ 0 ∨ displacement z ≠ 0 := by
    by_contra! bad
    unfold harmonicShift displacement at bad
    exact ne (Prod.ext (by omega) (by omega))
  refine ⟨?_,?_,ki.symm ▸ bound,?_⟩
  · intro hw
    apply diff.resolve_left (not_not.mpr hw)
    apply short
    rw [ki]
    exact (axes.2 (by simpa [hw] using wi.symm)).trans_lt thin
  · intro hk
    apply diff.resolve_right (not_not.mpr hk)
    apply short
    rw [wi]
    apply (axes.1 (by simpa [hk] using ki.symm)).trans_lt
    change 2*E*J*v < 1 at thin
    linarith
  · simpa only [remainder,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast,
      wi,ki,h,q,F] using rem

def cutoff : ℝ := (2*E)^50

theorem thin_of_large (ht : 1 ≤ T) (S : Scales T ρ U J H) (big : cutoff < T) :
    2*E*J*width ρ U J 5 < 1 := by
  have tp : 0 < T := by linarith
  have ep : 0 < E := by unfold E; positivity
  have power : 2*E < T^(1/50:ℝ) := by
    by_contra! bad
    have cmp := pow_le_pow_left₀ (by positivity) bad 50
    rw [← Real.rpow_mul_natCast tp.le,show (1/50:ℝ)*↑(50:ℕ) = 1 by norm_num,
      Real.rpow_one] at cmp
    exact (not_le.mpr big) cmp
  rw [mul_assoc (2*E)]
  apply (mul_le_mul_of_nonneg_left S.jv (by positivity : 0 ≤ 2*E)).trans_lt
  rw [Real.rpow_neg tp.le, ← div_eq_mul_inv]
  exact (div_lt_one (by positivity)).mpr power

theorem pop {H : ℕ} {U : ℝ} (hu : 1 ≤ U) :
    ((sites H (band U)).card:ℝ) ≤ 3*(H*U) := by
  rw [sites,card_product,Nat.card_Ico,show 2*H-H=H by omega,Nat.cast_mul]
  exact (mul_le_mul_of_nonneg_left (band_card hu).2 (Nat.cast_nonneg _)).trans_eq (by ring)

theorem trivial_count {ε L : ℝ} (ht : 1 ≤ T) (he : 0 ≤ ε) (hu : 1 ≤ U)
    (size : (H:ℝ)*U ≤ T) (small : T ≤ L) :
    (pairs J T ω (sites H (band U)):ℝ) ≤ (9*L)*(H*U)*T^ε := by
  classical
  have cap : (ordered J T ω (sites H (band U))).card ≤
      (sites H (band U) ×ˢ sites H (band U)).card := card_le_card (filter_subset _ _)
  rw [ordered_card,card_product] at cap
  apply (Nat.cast_le.mpr cap).trans
  rw [Nat.cast_mul]
  apply (mul_le_mul (pop hu) (pop hu) (Nat.cast_nonneg _) (by positivity)).trans
  rw [show 3*((H:ℝ)*U)*(3*(H*U)) = (9*((H:ℝ)*U))*(H*U) by ring]
  apply le_trans _ (le_mul_of_one_le_right (by have := ht.trans small; positivity)
    (Real.one_le_rpow ht he))
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (size.trans small)
    (by norm_num : (0:ℝ) ≤ 9)) (by positivity)

theorem width_price {j : ℝ} (R : Rectangle T ρ U H)
    (S : Scales T ρ U j H) (ht : 1 ≤ T) :
    let v := width ρ U j 5
    v*(1+2*(2*E*(H*j*v)+F*(H*U*v^2))) ≤ 1+4*E+2*F := by
  intro v
  have ep : 0 < E := by unfold E; positivity
  have fp : 0 < F := by unfold F A; positivity
  have up := R.u
  have rp := R.rho
  have jp := zero_lt_one.trans_le S.jp
  have vp : 0 < v := by unfold v width; positivity
  have v₁ : v ≤ 1 := (le_mul_of_one_le_left vp.le S.jp).trans
    (S.jv.trans (Real.rpow_le_one_of_one_le_of_nonpos ht (by norm_num)))
  have h₂ : H*j*v^2 ≤ 1 := S.hjv
  have h₃ : H*U*v^3 ≤ 1 := by
    rw [show H*U*v^3 = width ρ U j 6*(H*j*v^2) by unfold v width; field_simp]
    exact (mul_le_mul S.a h₂ (by positivity) zero_le_one).trans_eq (one_mul 1)
  linarith only [v₁,mul_le_mul_of_nonneg_left h₂ ep.le,mul_le_mul_of_nonneg_left h₃ fp.le]

/-- The entire zero-integer contribution, including small T and both
coordinate axes. The bound is uniform in the phase shift. -/
theorem zero_count {ε : ℝ} (he : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ {H J : ℕ} {T ρ U ω : ℝ}, 1 ≤ T → 1 ≤ U →
    Rectangle T ρ U H → Scales T ρ U J H →
      ((zero J T ω (sites H (band U))).card:ℝ) ≤ K*(H*U)*T^ε := by
  classical
  obtain ⟨C,cp,bound⟩ := count_widths he
  let K := 3+2*A*(1+4*E+2*F)*C
  have ap : 0 < A := by unfold A; positivity
  have ep : 0 < E := by unfold E; positivity
  have fp : 0 < F := by unfold F; positivity
  have kp : 0 < K := by unfold K; positivity
  refine ⟨max K (9*cutoff),kp.trans_le (le_max_left ..),?_⟩
  intro H J T ρ U ω ht hu R S
  have up := R.u
  have rp := R.rho
  have tp := R.t
  have jp := zero_lt_one.trans_le S.jp
  by_cases small : T ≤ cutoff
  · have subset : (zero J T ω (sites H (band U))).card ≤ pairs J T ω (sites H (band U)) := by
      rw [← ordered_card]
      exact card_le_card (filter_subset _ _)
    apply ((Nat.cast_le.mpr subset).trans (trivial_count ht he.le hu S.size small)).trans
    gcongr
    exact le_max_right ..
  let v := width ρ U J 5
  let V := 2*E*((H:ℝ)*J*v)+F*(H*U*v^2)
  have vp : 0 < v := by unfold v width; positivity
  have loc := zero_localization (ω:=ω) R S.hp S.hu jp S.ju (thin_of_large ht S (lt_of_not_ge small))
  have estimate := bound up S.size tp (by positivity : 0 ≤ A*U*v) (by unfold V; positivity : 0 ≤ V) loc
  have h₁ := (pop (H:=H) hu).trans (le_mul_of_one_le_right (by positivity)
    (Real.one_le_rpow ht he.le))
  have h₂ : v*(1+2*V) ≤ 1+4*E+2*F := width_price R S ht
  apply estimate.trans
  calc
    _ ≤ 3*(H*U)*T^ε + (H*(2*A)*U*(C*T^ε))*(1+4*E+2*F) := by
      apply add_le_add h₁
      apply le_trans _ (mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ H*(2*A)*U*(C*T^ε)))
      exact le_of_eq (by ring)
    _ = K*(H*U)*T^ε := by unfold K; ring
    _ ≤ _ := by gcongr; exact le_max_left ..

end GaussCircle.Dual.Pair
