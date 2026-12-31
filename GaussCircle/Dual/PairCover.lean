module

public import GaussCircle.Dual.PairRectangle

/-! The ordered pair count on a nonzero-winding dyad is controlled by
the number of near-integers for the eliminated phase [C, (4.9)]. -/
set_option maxHeartbeats 1400000
@[expose] public noncomputable section
namespace GaussCircle.Dual.Pair
open Real Finset

variable {T ρ U r : ℝ} {H J : ℕ}

theorem dyad_candidates (R : Rectangle T ρ U H) (S : Scales T ρ U J H)
    (rp : 0 < r) (ru : r ≤ (2000*2^6)*width ρ U J 6)
    (sm : width ρ U J 5/r ≤ thinRatio) (p : OrderedPair)
    (mem : p ∈ dyad J H T U 0 r) :
    ∃ a ∈ windowBox (Z ρ U r) (U*r) H,
      ∃ w ∈ shifts T (width ρ U J 5) r H a, p ∈ candidates U (width ρ U J 5) r a w := by
  classical
  obtain ⟨s,t⟩ := p
  obtain ⟨hz,lo,hi⟩ := mem_filter.mp mem
  obtain ⟨hp,_⟩ := mem_filter.mp hz
  obtain ⟨hp',⟨n,hn⟩,h5,_⟩ := mem_filter.mp hp
  obtain ⟨hs,ht⟩ := mem_product.mp hp'
  change |fourth T s-fourth T t-n| ≤ _ at hn
  rcases le_total 0 (displacement (s,t):ℝ) with h | h
  · rw [abs_of_nonneg h] at lo hi
    have o : Oriented T ρ U r H J s t (displacement (s,t)) n :=
      ⟨R,S,hs,ht,rp,ru,sm,by simp [displacement],lo,hi,hn,h5⟩
    exact o.locate
  · rw [abs_of_nonpos h,show -(displacement (s,t):ℝ) = (displacement (t,s):ℝ)
      by simp [displacement]] at lo hi
    have o : Oriented T ρ U r H J t s (displacement (t,s)) ((-n:ℤ):ℝ) := by
      refine ⟨R,S,ht,hs,rp,ru,sm,by simp [displacement],lo,hi,?_,?_⟩
      · rw [Int.cast_neg,show fourth T t-fourth T s - -(n:ℝ) =
          -(fourth T s-fourth T t-n) by ring,abs_neg]
        exact hn
      · rw [abs_sub_comm]
        exact h5
    obtain ⟨a,ha,w,hw,hm⟩ := o.locate
    exact ⟨a,ha,w,hw,candidates_swap hm⟩

theorem dyad_rectangle (R : Rectangle T ρ U H) (S : Scales T ρ U J H)
    (rp : 0 < r) (ru : r ≤ (2000*2^6)*width ρ U J 6)
    (sm : width ρ U J 5/r ≤ thinRatio) :
    let v := width ρ U J 5
    ((dyad J H T U 0 r).card:ℝ) / (H*U) ≤
      4000000 * (v/(H*r)) * ∑ a ∈ windowBox (Z ρ U r) (U*r) H,
        ((shifts T v r H a).card:ℝ) := by
  intro v
  have up := R.u
  have hr := R.rho
  have hp := S.hp
  have hj := zero_lt_one.trans_le S.jp
  have vp : 0 < v := by unfold v width; positivity
  have hfit : 1 ≤ 128000*(U*v/r) := by
    rw [← mul_div_assoc,le_div_iff₀ rp,one_mul]
    have eq : U*v = (J:ℝ)*width ρ U J 6 := by unfold v width; field_simp
    rw [eq]
    norm_num at ru
    exact ru.trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left
      (by unfold width; positivity) S.jp) (by norm_num))
  let F := fun a => (shifts T v r H a).biUnion (candidates U v r a)
  have cover (p) (h : p ∈ dyad J H T U 0 r) :
      ∃ a ∈ windowBox (Z ρ U r) (U*r) H, p ∈ F a := by
    obtain ⟨a,ha,w,hw,hm⟩ := dyad_candidates R S rp ru sm p h
    exact ⟨a,ha,mem_biUnion.mpr ⟨w,hw,hm⟩⟩
  have size (a : Triple) : ((F a).card:ℝ) ≤ (shifts T v r H a).card *
      (4000000*(U*v/r)) :=
    Cubic.count_cover_const (candidates U v r a) _ (fun _ h => mem_biUnion.mp h)
      (fun w _ => candidates_card up vp rp hfit a w)
  apply (div_le_iff₀ (by positivity)).mpr
  apply (Cubic.count_cover F _ cover (fun a _ => size a)).trans_eq
  rw [← sum_mul]
  have finish (x y : ℝ) : x*(4000000*(U*y/r)) =
      4000000*(y/(H*r))*x*(H*U) := by field_simp
  exact finish _ _

end GaussCircle.Dual.Pair
