module

public import GaussCircle.Dual.PairColumns

/-! When the rounded cutoff is below two, count the integer shifts directly.
The cutoff controls the unit term and cubic balance controls the window length. -/
set_option maxHeartbeats 1000000
@[expose] public noncomputable section
namespace GaussCircle.Dual.Pair
open Real Finset

theorem tiny_cutoff {T ρ U r : ℝ} {H J : ℕ}
    (R : Rectangle T ρ U H) (S : Scales T ρ U J H)
    (rp : 0 < r) (ru : r ≤ (2000*2^6)*width ρ U J 6)
    (sm : width ρ U J 5/r ≤ thinRatio) (B : Balance ρ U (width ρ U J 5) H)
    (tiny : Q cut ρ U (width ρ U J 5) r < 2) :
    ((dyad J H T U 0 r).card:ℝ) ≤ 10^100*(H*U) := by
  let v := width ρ U J 5
  let d := shiftConst * ((H:ℝ)*v^2/r)
  let I := windowBox (Z ρ U r) (U*r) H
  have up := R.u
  have hp := S.hp
  have hr := R.rho
  have hj := zero_lt_one.trans_le S.jp
  have vp : 0 < v := by unfold v width; positivity
  have cp : 0 < shiftConst := by unfold shiftConst; positivity
  have dp : 0 ≤ d := by unfold d; positivity
  have count (a : Triple) : ((shifts T v r H a).card:ℝ) ≤ 1+2*d := by
    have h : predicted T a-d ≤ predicted T a+d := by linarith only [dp]
    exact (Cubic.count_integers h).trans_eq (by ring)
  have total := sum_le_sum (s := I) (fun a _ => count a)
  rw [sum_const,nsmul_eq_mul] at total
  have box := windowBox_card (show 0 < Z ρ U r by unfold Z; positivity) (mul_pos up rp) H
  have small : scale ρ U v r ≤ 16*shiftConst := by
    have h := Nat.lt_of_floor_lt (show ⌊cut*scale ρ U v r⌋₊ < 2 from tiny)
    rw [Nat.cast_ofNat,cut,div_mul_eq_mul_div,one_mul,div_lt_iff₀ (by positivity)] at h
    linarith only [h]
  have cubic : (H:ℝ)*ρ*v^3/U^3 ≤ 1 := (div_le_one (by positivity)).mpr B.cubic
  have price : scale ρ U v r * (1+2*d) ≤ 18*shiftConst := by
    calc
      _ = scale ρ U v r + 2*shiftConst*((H:ℝ)*ρ*v^3/U^3) := by
        unfold scale d
        field_simp
      _ ≤ 16*shiftConst + 2*shiftConst*1 :=
        add_le_add small (mul_le_mul_of_nonneg_left cubic (by positivity))
      _ = _ := by ring
  apply (div_le_iff₀ (by positivity : 0 < (H:ℝ)*U)).mp
  apply (dyad_rectangle R S rp ru sm).trans
  apply (mul_le_mul_of_nonneg_left
    (total.trans (mul_le_mul_of_nonneg_right box (by positivity)))
    (by positivity : 0 ≤ 4000000*(v/(H*r)))).trans
  calc
    _ = 4000000*(2*10^12)*(scale ρ U v r * (1+2*d)) := by
      unfold Z scale
      field_simp
    _ ≤ 4000000*(2*10^12)*(18*shiftConst) :=
      mul_le_mul_of_nonneg_left price (by positivity)
    _ ≤ _ := by norm_num [shiftConst]

end GaussCircle.Dual.Pair
