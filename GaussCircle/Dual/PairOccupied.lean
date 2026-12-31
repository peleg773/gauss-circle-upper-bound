module

public import GaussCircle.Dual.PairCutoff

/-! In this range the small-Q dyads are empty for sufficiently large T.
Indeed U b grows by a power even at p = .6255 and m = 1/2. -/

set_option maxHeartbeats 1000000
@[expose] public noncomputable section
namespace GaussCircle.Dual.Pair
open Finset

variable {T p m ρ U r c ω : ℝ} {H J : ℕ}

def G : ℝ := 8*100^5
def threshold (c : ℝ) := max largeCutoff ((2*G*32/c)^1500)

theorem occupied (R : Rectangle T ρ U H) (S : Scales T ρ U J H)
    (small : U/(J:ℝ)^5 ≤ 1/200) (ne : (dyad J H T U ω r).Nonempty) :
    1 ≤ G*Z ρ U r ∧ r ≤ (2000*2^6)*width ρ U J 6 := by
  classical
  obtain ⟨z,hz⟩ := ne
  obtain ⟨mem,lo,hi⟩ := mem_filter.mp hz
  obtain ⟨a,b⟩ := gap R S small z mem
  have up := R.u
  have rp := R.rho
  constructor
  · have cmp := a.trans (mul_le_mul_of_nonneg_right hi.le
      (by positivity : 0 ≤ 2*ρ*(100/U)^5))
    apply (show (1:ℝ) ≤ 2*(2*r*U*(2*ρ*(100/U)^5)) by linarith only [cmp]).trans_eq
    unfold G Z
    field_simp
    ring
  · apply (mul_le_mul_iff_left₀ up).mp
    exact (lo.trans b).trans_eq (by ring)

theorem width_lower (ht : 1 ≤ T) (lo : 0.6255 ≤ p) (mh : m ≤ 1/2) :
    T^(1/1500:ℝ) ≤ 32*(T^(p-m)*width (T^p) (T^(p-m)) (sixthLength T p m) 5) := by
  have tp : 0 < T := by linarith
  have ju := (sixth_bounds ht lo mh).2.2
  calc
    _ ≤ T^((p-m)+(p-m)*↑(5:ℕ)-(p+(ξ p-m)*↑(5:ℕ))) := by
      apply Real.rpow_le_rpow_of_exponent_le ht
      push_cast
      unfold ξ
      linarith
    _ = 32*(T^(p-m)*width (T^p) (T^(p-m)) (2*T^(ξ p-m)) 5) := by
      rw [Real.rpow_sub tp, Real.rpow_add tp (p-m), Real.rpow_add tp p,
        Real.rpow_mul_natCast tp.le, Real.rpow_mul_natCast tp.le]
      unfold width
      field_simp
      norm_num
    _ ≤ _ := by
      have jp : 0 < (sixthLength T p m:ℝ) := (show 0 < T^(ξ p-m) by positivity).trans_le
        (sixth_bounds ht lo mh).2.1
      unfold width
      gcongr

theorem occupied_Q (ht : 1 ≤ T) (lo : 0.6255 ≤ p) (mh : m ≤ 1/2)
    (R : Rectangle T (T^p) (T^(p-m)) H)
    (S : Scales T (T^p) (T^(p-m)) (sixthLength T p m) H)
    (cp : 0 < c) (big : threshold c < T)
    (ne : (dyad (sixthLength T p m) H T (T^(p-m)) ω r).Nonempty) :
    2 ≤ Q c (T^p) (T^(p-m)) (width (T^p) (T^(p-m)) (sixthLength T p m) 5) r := by
  have tp := R.t
  have gp : 0 < G := by unfold G; positivity
  have small := freq_small ht lo mh ((le_max_left ..).trans_lt big)
  have bound := (occupied R S small ne).1
  have power : 2*G*32/c ≤ T^(1/1500:ℝ) := by
    by_contra! bad
    have cmp := pow_le_pow_left₀ (by positivity) bad.le 1500
    rw [← Real.rpow_mul_natCast tp.le,show (1/1500:ℝ)*↑(1500:ℕ) = 1 by norm_num,
      Real.rpow_one] at cmp
    exact (not_le.mpr ((le_max_right ..).trans_lt big)) cmp
  let U := T^(p-m)
  let ρ := T^p
  let v := width ρ U (sixthLength T p m) 5
  have uv : 2*G ≤ c*(U*v) := by
    have h := (div_le_iff₀ cp).mp (power.trans (width_lower ht lo mh))
    change 2*G*32 ≤ 32*(U*v)*c at h
    linarith
  have vp : 0 ≤ v := by unfold v ρ U width; positivity
  have up : 0 < U := R.u
  have cmp := mul_le_mul uv bound zero_le_one (by positivity)
  change 2 ≤ ⌊c*scale ρ U v r⌋₊
  apply (Nat.le_floor _)
  push_cast
  apply (mul_le_mul_iff_left₀ gp).mp
  rw [mul_one] at cmp
  apply cmp.trans_eq
  change c*(U*v)*(G*Z ρ U r) = _
  unfold Z scale
  field_simp

end GaussCircle.Dual.Pair
