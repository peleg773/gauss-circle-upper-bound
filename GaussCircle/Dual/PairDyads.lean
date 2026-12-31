/-
Adapted from Marcin Bartosiak's gauss-circle-23-74 (Apache-2.0).
Modified imports, namespaces and statements. See PairProvenance.md.
-/
module

public import GaussCircle.Dual.PairZero

set_option maxHeartbeats 1000000
@[expose] public noncomputable section
namespace GaussCircle.Dual.Pair
open Finset

def displacementDyads (U : ℝ) : Finset ℤ := Icc (-⌈Real.logb 2 U⌉) 1

theorem locate_dyad {U k : ℝ} (up : 0 < U) (low : 1 ≤ k) (high : k ≤ 2*U) :
    ∃ i ∈ displacementDyads U, (2:ℝ)^i*U ≤ k ∧ k < 2*(2:ℝ)^i*U := by
  have two : (1:ℝ)<2 := by norm_num
  have kp := zero_lt_one.trans_le low
  have p := div_pos kp up
  let x := Real.logb 2 (k/U)
  let i := ⌊x⌋
  have l : -Real.logb 2 U ≤ x := by
    rw [← Real.logb_inv]
    apply Real.logb_le_logb_of_le two (inv_pos.mpr up)
    rw [← one_div]
    exact div_le_div_of_nonneg_right low up.le
  have h : x ≤ 1 := (Real.logb_le_iff_le_rpow two p).mpr (by
    rw [Real.rpow_one]; exact (div_le_iff₀ up).mpr high)
  have idx : -⌈Real.logb 2 U⌉ ≤ i := Int.le_floor.mpr
    (by push_cast; linarith only [Int.le_ceil (Real.logb 2 U),l])
  have top : i ≤ 1 := by exact_mod_cast (Int.floor_le x).trans h
  have lowpow := (Real.le_logb_iff_rpow_le two p).mp (Int.floor_le x)
  have highpow := (Real.logb_lt_iff_lt_rpow two p).mp (Int.lt_floor_add_one x)
  rw [Real.rpow_intCast] at lowpow
  rw [Real.rpow_add (by norm_num),Real.rpow_intCast,Real.rpow_one,mul_comm] at highpow
  exact ⟨i,mem_Icc.mpr ⟨idx,top⟩,(le_div_iff₀ up).mp lowpow,(div_lt_iff₀ up).mp highpow⟩

theorem dyad_population {U T δ : ℝ} (u1 : 1 ≤ U) (uT : U ≤ T) (hd : 0 < δ) :
    ((displacementDyads U).card:ℝ) ≤ (3+1/(δ*Real.log 2))*T^δ := by
  have tp := zero_lt_one.trans_le (u1.trans uT)
  have up := zero_lt_one.trans_le u1
  have lp := Real.log_pos (by norm_num : (1:ℝ)<2)
  have logp := Real.logb_nonneg (by norm_num : (1:ℝ)<2) u1
  have ceilp : 0 ≤ ⌈Real.logb 2 U⌉ := Int.ceil_nonneg logp
  have card : ((displacementDyads U).card:ℤ)=1+1-(-⌈Real.logb 2 U⌉) :=
    Int.card_Icc_of_le (-⌈Real.logb 2 U⌉) 1 (by omega)
  have card' : ((displacementDyads U).card:ℝ)=1+1-(- (⌈Real.logb 2 U⌉:ℝ)) := by exact_mod_cast card
  have hlog := (Real.log_le_log up uT).trans (Real.log_le_rpow_div tp.le hd)
  have upper := Int.ceil_lt_add_one (Real.logb 2 U)
  have pow := Real.one_le_rpow (u1.trans uT) hd.le
  rw [card']
  have h : Real.logb 2 U ≤ (1/(δ*Real.log 2))*T^δ := by
    unfold Real.logb
    apply (div_le_iff₀ lp).mpr
    exact hlog.trans_eq (by field_simp)
  nlinarith only [upper,h,pow]

open scoped Classical in
/-- Both orientations of the dyad in (4.6)–(4.9). -/
def dyad (J H : ℕ) (T U ω r : ℝ) :=
  (nonzero J T ω (sites H (band U))).filter fun z =>
    r*U ≤ |(displacement z:ℝ)| ∧ |(displacement z:ℝ)| < 2*r*U

variable {T ρ U p m ω r : ℝ} {H J : ℕ}

def largeCutoff : ℝ := 200^1000

theorem freq_small (ht : 1 ≤ T) (lo : 0.6255 ≤ p) (mh : m ≤ 1/2)
    (big : largeCutoff < T) :
    T^(p-m)/(sixthLength T p m:ℝ)^5 ≤ 1/200 := by
  have tp : 0 < T := by linarith
  have power : 200 < T^(1/1000:ℝ) := by
    by_contra! bad
    have cmp := pow_le_pow_left₀ (by positivity) bad 1000
    rw [← Real.rpow_mul_natCast tp.le,show (1/1000:ℝ)*↑(1000:ℕ) = 1 by norm_num,
      Real.rpow_one] at cmp
    exact (not_le.mpr big) cmp
  calc
    _ ≤ T^(p-m)/(T^(ξ p-m))^5 := by
      have := (sixth_bounds ht lo mh).2.1
      gcongr
    _ ≤ T^(-(1/1000):ℝ) := by
      rw [← Real.rpow_mul_natCast tp.le,← Real.rpow_sub tp]
      apply Real.rpow_le_rpow_of_exponent_le ht
      push_cast
      unfold ξ
      linarith
    _ ≤ _ := by rw [Real.rpow_neg tp.le,one_div (200:ℝ)]; exact inv_anti₀ (by norm_num) power.le

/-- A nonzero winding forces a large enough frequency displacement.
The two tests 5 and 6 also impose its upper cutoff. -/
theorem gap (R : Rectangle T ρ U H) (S : Scales T ρ U J H)
    (small : U/(J:ℝ)^5 ≤ 1/200) (z : OrderedPair)
    (hz : z ∈ nonzero J T ω (sites H (band U))) :
    1/2 ≤ |(displacement z:ℝ)| * (2*ρ*(100/U)^5) ∧
    |(displacement z:ℝ)| ≤ (2000*2^6)*U*width ρ U J 6 := by
  classical
  obtain ⟨mem,turn⟩ := mem_filter.mp hz
  obtain ⟨sites',cl⟩ := mem_filter.mp mem
  obtain ⟨hs,ht⟩ := mem_product.mp sites'
  have up := R.u
  have rp := R.rho
  have jp := zero_lt_one.trans_le S.jp
  have qs := band_pos up _ (mem_product.mp hs).2
  have qt := band_pos up _ (mem_product.mp ht).2
  have th := (band_bounds up (mem_product.mp ht).2).2
  obtain ⟨h5,h6⟩ := fifth_sixth cl
  have dk : (displacement z:ℝ) = (z.2.2:ℝ)-z.1.2 := by simp [displacement]
  refine ⟨?_,by rw [dk]; exact displacement_bound R hs ht jp S.ju 5 h5 h6⟩
  obtain ⟨n,hn⟩ := cl.1
  have hn' : n ≠ 0 := by
    intro he
    apply turn
    simpa [noTurn,he] using hn
  have n1 : 1 ≤ |(n:ℝ)| := by
    have : 1 ≤ |n| := by rw [le_abs]; omega
    exact_mod_cast this
  have err : ((J:ℝ)^4)⁻¹ ≤ 1/100 := by
    rw [show ((J:ℝ)^4)⁻¹ = (J:ℝ)/(J:ℝ)^5 by field_simp]
    exact (div_le_div_of_nonneg_right S.ju (by positivity : 0 ≤ (J:ℝ)^5)).trans
      (by rw [mul_div_assoc]; linarith only [small])
  have low : 1 ≤ |ordinate T z.2 4-ordinate T z.1 4| := by
    rw [fourth_eq T ω,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 128/5)]
    let d := coeffs T ω z.1 3-coeffs T ω z.2 3
    have le : |(n:ℝ)| ≤ |d|+|d-n| := by
      simpa only [sub_sub_cancel] using abs_sub d (d-n)
    change |d-n| ≤ _ at hn
    change 1 ≤ 128/5*|d|
    linarith only [le,n1,hn,err]
  have eq : ordinate T z.2 4-ordinate T z.1 4 =
      (z.2.2:ℝ)*(ordinate T z.2 5-ordinate T z.1 5)+(displacement z:ℝ)*ordinate T z.1 5 := by
    rw [dk,mul_sub,sub_mul,ordinate_step T z.2 qt 4,ordinate_step T z.1 qs 4]
    ring
  rw [eq] at low
  have upper := low.trans (abs_add_le ..)
  have pos : 0 ≤ ordinate T z.1 5 := by unfold ordinate amplitude; positivity
  rw [abs_mul,abs_mul,abs_of_pos qt,abs_of_nonneg pos] at upper
  have first := mul_le_mul th h5 (abs_nonneg _) (by positivity)
  have second := mul_le_mul_of_nonneg_left (ordinate_bounds R hs 5).2 (abs_nonneg (displacement z:ℝ))
  have h := upper.trans (add_le_add first second)
  rw [show 2*U*(50/(J:ℝ)^5) = 100*(U/(J:ℝ)^5) by ring] at h
  linarith only [h,small]

theorem cover (R : Rectangle T ρ U H) (S : Scales T ρ U J H)
    (small : U/(J:ℝ)^5 ≤ 1/200) (ω : ℝ) :
    ((nonzero J T ω (sites H (band U))).card:ℝ) ≤
      ∑ i ∈ displacementDyads U, ((dyad J H T U ω ((2:ℝ)^i)).card:ℝ) := by
  classical
  let f := fun i : ℤ => dyad J H T U ω ((2:ℝ)^i)
  have sub : nonzero J T ω (sites H (band U)) ⊆ (displacementDyads U).biUnion f := by
    intro z hz
    have h := (gap R S small z hz).1
    have nz : displacement z ≠ 0 := by
      intro eq
      rw [eq,Int.cast_zero,abs_zero,zero_mul] at h
      norm_num at h
    have h₁ : 1 ≤ |(displacement z:ℝ)| := by
      have : 1 ≤ |displacement z| := by rw [le_abs]; omega
      exact_mod_cast this
    obtain ⟨s,t⟩ := mem_product.mp (mem_filter.mp (mem_filter.mp hz).1).1
    have h₂ : |(displacement z:ℝ)| ≤ 2*U := by
      rw [displacement,Int.cast_sub,Int.cast_natCast,Int.cast_natCast,abs_le]
      constructor <;> linarith [(band_bounds R.u (mem_product.mp s).2).2,
        (band_bounds R.u (mem_product.mp t).2).2,Nat.cast_nonneg (α:=ℝ) z.1.2,
        Nat.cast_nonneg (α:=ℝ) z.2.2]
    obtain ⟨i,hi,l,u⟩ := locate_dyad R.u h₁ h₂
    exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hz,l,u⟩⟩
  exact_mod_cast (card_le_card sub).trans card_biUnion_le

end GaussCircle.Dual.Pair
