module

public import GaussCircle.Dual.LowCount
public import GaussCircle.Dual.LowCost
public import GaussCircle.Branches
public import GaussCircle.Dual.PairScales

/-! An alternative to the low-p exponent pair in §7.2. This uses only
the same degree-five discrete sieve as the neighboring range. -/
set_option maxHeartbeats 1200000
@[expose] public noncomputable section
namespace GaussCircle.Dual.Low
open Finset Real

theorem of_wang (wa : Wang.Lemma22) : LowEstimate := by
  intro ε he
  obtain ⟨C,hc,sieve⟩ := wa ε he
  have kp : 0 < total C ε := by
    unfold total factor deltaCost ratioCost fifthConstant
    positivity
  refine ⟨52428800000+1568*total C ε,by positivity,?_⟩
  intro T hT b H hh hr hi
  have ht : 1 ≤ T := by linarith
  have lo := hr.1.le
  have ml := hr.2.2.le
  have mh := (b.parameters hT).1
  apply block_of_rows b hT hh (Dual.length_le b hT hr.2.1.le) he.le
  intro ω _ l u a ha incl
  have R := of_block b hT hh
  have Hsize := Pair.block_height b hT hh
  let J := length T b.p b.m
  have j2 : 2 ≤ J := (bounds ht lo mh).1
  have jp : 0 < J := by omega
  have j4 : ((J:ℝ)^4)⁻¹ ≤ 1/4 := by
    rw [← one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    exact le_trans (by norm_num : (4:ℝ) ≤ 2^4)
      (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast j2) 4)
  have hd : 0 ≤ D' T b.p b.m := by unfold D'; positivity
  have pref := prefix_bound hc sieve jp j4 hd
    (fun s hs => ⟨fifth_nn T ω s, (R.box ω hs).2⟩) (count ht lo mh R ω)
  have rows := rows_of_prefix (k := .six) R.t.le jp
    (by norm_num : (0:ℝ) < 100^7*3^7)
    (by unfold Wang.terms budget D; positivity) (band_pos R.u)
    (fun _ hs => variation ht lo mh R hs) pref l u a ha incl
  have pop := population ht (by linarith) R
  exact (mul_le_mul_of_nonneg_left rows (Real.rpow_nonneg R.t.le _)).trans
    (price ht lo hi mh ml Hsize pop.1 pop.2 hc he)

end GaussCircle.Dual.Low
