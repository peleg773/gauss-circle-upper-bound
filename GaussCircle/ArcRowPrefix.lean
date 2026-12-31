module

public import GaussCircle.ArcRowClip
public import GaussCircle.ArcRowPhysical
public import GaussCircle.ArcRowCost

/-! Pointwise third transformation of the unweighted prefix in the
actual sampling window of Lemma 7. All three cuts are simultaneous. -/
set_option maxHeartbeats 1500000
@[expose] public noncomputable section
namespace GaussCircle.Arc.Third
open Real Finset

def clipped (ℓ α u v ω : ℝ) (S : Finset ℤ) :=
  if h : S.Nonempty then dual ℓ α u v ω (S.min' h) (S.max' h) else 0

def transformed (K L c : ℝ) (J : Cuts) (v α u ω : ℝ) :=
  ∑ r ∈ labels L c, clipped r.2 α u v ω (rowSet K L c J r)

def remainder (K L t : ℝ) := t+√(L/K)*log (2+L)

private theorem reduce_row {K L c u ω t : ℝ} (kp : 0 < K) (lp : 0 < L)
    (ht : 1 ≤ t) (hc : 2 ≤ c) (hk : 256*c^3 ≤ K)
    (up : 0 < u) (ho : |ω| ≤ 2*c^2)
    (hu : √K/(2*c*t^2) ≤ √u) (hu' : √u ≤ c*√K/t^2)
    {B A : ℝ} (ctrl : Quadratic.Controls B) (ap : 0 < A)
    (hA : ∀ ℓ a : ℝ, 0 < a → a ≤ 2*c^3*K → L/(2*c^3*t^2) ≤ size ℓ u a →
      size ℓ u a ≤ 2*c^3*L → errorBound B ℓ u a ≤ A*(t*√(K/L)+log (2+L)))
    (v α : ℝ) (J : Cuts) (r : ℤ × ℤ) :
    ‖(∑ k ∈ rowSet K L c J r, e (thirdPhase r.2 α u (-v) ω k)) -
      clipped r.2 α u v ω (rowSet K L c J r)‖ ≤ A*(t*√(K/L)+log (2+L)) := by
  have cp : 0 < c := by linarith
  have tp := zero_lt_one.trans_le ht
  have hl := log_nonneg (show 1 ≤ 2+L by linarith)
  let S := rowSet K L c J r
  by_cases h : S.Nonempty
  · let i := S.min' h
    let j := S.max' h
    have hi : i ∈ S := S.min'_mem h
    have hj : j ∈ S := S.max'_mem h
    obtain ⟨⟨kl,ku⟩,ll,lu⟩ := (mem_support.mp (mem_row.mp hi).1).1
    have lpos := (div_pos lp cp).trans_le ll
    have ip := (div_pos kp cp).trans_le kl
    have hi' : 256*c^2 ≤ (i:ℝ) := by
      apply le_trans _ kl
      rw [le_div_iff₀ cp]
      linarith only [hk]
    have hij : i ≤ j := S.min'_le _ hj
    have es : S = Icc i j := by
      ext n
      rw [mem_Icc]
      exact ⟨fun hn => ⟨S.min'_le n hn,S.le_max' n hn⟩,
        fun hn => consecutive kp lp cp hi hj hn.1 hn.2⟩
    have c2 := pow_le_pow_left₀ (by norm_num) hc 2
    have ci : c ≤ 2*c^3 := by linarith only [mul_le_mul_of_nonneg_left c2 cp.le,cp]
    have hv := physical_bounds kp lp ht hc kl ku ll lu hu hu'
    change ‖(∑ k ∈ S, _) - clipped _ _ _ _ _ S‖ ≤ _
    rw [clipped,dite_eq_left h]
    conv_lhs => arg 1; lhs; rw [es]
    exact (transform α v ctrl lpos up (by linarith only [hi',c2]) hij (dyadic kp cp hi hj)
      (by linarith only [ho,hi'])).trans (hA _ _ ip
        (ku.trans (mul_le_mul_of_nonneg_right ci kp.le)) hv.1 hv.2)
  · have he : rowSet K L c J r = ∅ := not_nonempty_iff_eq_empty.mp h
    simp only [he,sum_empty,clipped,Finset.not_nonempty_empty,dite_false,sub_zero,norm_zero]
    positivity

private theorem normalize {K L t : ℝ} (kp : 0 < K) (lp : 0 < L) :
    L * (t*√(K/L)+log (2+L)) = √(K*L)*remainder K L t := by
  rw [remainder,sqrt_mul kp.le,sqrt_div kp.le,sqrt_div lp.le]
  have hk := sqrt_pos.mpr kp
  have hl := sqrt_pos.mpr lp
  field_simp
  ring_nf
  rw [sq_sqrt lp.le,show (√L)^3 = (√L)^2*√L by ring,sq_sqrt lp.le]
  ring

/-- For all physical points and all cuts, the dual sum approximates the
unweighted original sum with the normalized error from page 24. -/
theorem prefix_transform {c : ℝ} (hc : 2 ≤ c) (R : ℝ) :
    ∃ D : ℝ, 0 < D ∧ ∀ (K L t : ℝ), 256*c^3 ≤ K → 0 < L → 1 ≤ t → t^2 ≤ R*L →
      ∀ x ∈ window K t c, ∃ u ω : ℝ, 0 < u ∧ x = physical (x 0) (x 1) u ω ∧
        |ω| ≤ 2*c^2 ∧ ∀ J : Cuts,
        ‖prefixSum K L 0 (support K L c J) x - transformed K L c J (x 0) (x 1) u ω‖ /
          √(K*L) ≤ D*remainder K L t := by
  have cp : 0 < c := by linarith
  obtain ⟨B,hB,bd⟩ := Quadratic.uniform
  have ctrl : Quadratic.Controls B := ⟨hB,bd⟩
  have hC : 2 ≤ 2*c^3 := by linarith [pow_le_pow_left₀ (by norm_num) hc 3]
  let M := max (2*c^3) R
  have ml : 2*c^3 ≤ M := le_max_left _ _
  obtain ⟨A,ap,cost⟩ := cost_uniform hB (hC.trans ml)
  refine ⟨c^3*A,by positivity,?_⟩
  intro K L t hk lp ht hl x hx
  have kp := lt_of_lt_of_le (by positivity : 0 < 256*c^3) hk
  have tp := zero_lt_one.trans_le ht
  have lg := log_nonneg (show 1 ≤ 2+L by linarith)
  obtain ⟨u,ω,up,eq,ho,hu,hu'⟩ := vertical kp ht hc hx
  refine ⟨u,ω,up,eq,ho,fun J => ?_⟩
  have tl : t^2 ≤ M*L := hl.trans (mul_le_mul_of_nonneg_right (le_max_right ..) lp.le)
  have row := reduce_row kp lp ht hc hk up ho hu hu' ctrl ap
    (fun ℓ a pa ua ls us => cost K L t ℓ u a kp lp ht tl pa
      (ua.trans (mul_le_mul_of_nonneg_right ml kp.le))
      (le_trans (div_le_div_of_nonneg_left lp.le (by positivity)
        (mul_le_mul_of_nonneg_right ml (sq_nonneg t))) ls)
      (us.trans (mul_le_mul_of_nonneg_right ml lp.le))) (x 0) (x 1) J
  conv_lhs => lhs; arg 1; lhs; rw [eq,prefix_rows K L c J kp lp cp]
  rw [transformed,← sum_sub_distrib,div_le_iff₀ (by positivity)]
  apply (norm_sum_le_of_le _ (fun r _ => row r)).trans
  rw [sum_const,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right (labels_card lp cp) (by positivity :
    0 ≤ A*(t*√(K/L)+log (2+L)))).trans_eq
  rw [mul_mul_mul_comm,normalize kp lp]
  ring

end GaussCircle.Arc.Third
