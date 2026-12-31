module

public import GaussCircle.SmallHQuadratic

/-! Disjoint integer saddle windows and their combined quadratic error. -/
@[expose] public noncomputable section
namespace GaussCircle.SmallH

open VanDerCorput Real Finset
variable {T : ℝ} (b : Block T)

def central (X c : ℝ) (q : ℤ) : Finset ℤ :=
  b.indices.filter fun i => |(i : ℝ)-saddlePoint X c q| ≤
    window T b.p b.m * saddleWeight X q / 4096

def core (X c : ℝ) := (frequencies b X c).biUnion (central b X c)

theorem core_subset (X c : ℝ) : core b X c ⊆ b.indices := by
  intro i hi
  obtain ⟨q,_,h⟩ := mem_biUnion.mp hi
  exact (mem_filter.mp h).1

theorem central_consecutive (X c : ℝ) (q : ℤ) : Consecutive (central b X c q) := by
  apply (indices_consecutive b).cut
  intro i j k _ _ _ hij hjk hi hk
  have a : (i : ℝ) ≤ j := by exact_mod_cast hij
  have d : (j : ℝ) ≤ k := by exact_mod_cast hjk
  exact abs_le.mpr ⟨by linarith [(abs_le.mp hi).1], by linarith [(abs_le.mp hk).2]⟩

theorem close_real (hT : 4 ≤ T) (h₂ : 5*b.p ≤ 9*b.m)
    {X c : ℝ} (hx : b.H*T ≤ X) (hX : X ≤ 2*(b.H*T)) (hc : |c| ≤ 1)
    {q : ℤ} (hq : q ∈ frequencies b X c) {i : ℝ} (hi' : i ∈ b.interval)
    (hwin : |i-saddlePoint X c q| ≤ window T b.p b.m * saddleWeight X q / 4096) :
    |(q : ℝ) - 4*X/(4*i+c)^2| ≤ 1/16 := by
  have ht : 1 ≤ T := by linarith
  have hp : 0 < T := by linarith
  have hh : 0 < b.H := by linarith [b.Hge]
  have hxp : 0 < X := (by positivity : 0 < b.H*T).trans_le hx
  have hm := b.Mpos
  have hm' := M_ge b hT
  obtain ⟨hq',hsq⟩ := (mem_frequencies b hT hx hX hc q).mp hq
  obtain ⟨hia,hib⟩ := b.inside hi'
  obtain ⟨hqa,hqb⟩ := b.inside hsq
  have hqr : 0 < (q : ℝ) := by exact_mod_cast hq'
  have hr := saddle_range b hT hx hX hc hq' hsq
  let D := T ^ (b.m - b.p/2)
  let N := dualLength T b.p b.m
  have hn : 0 < N := hqr.trans_le hr.2
  have hv : 0 < window T b.p b.m := by unfold window; positivity
  have hd : 0 < D := by unfold D; positivity
  have hvd : window T b.p b.m ≤ D := rpow_le_rpow_of_exponent_le ht (by linarith)
  have hw : saddleWeight X q ≤ 32*D := saddleWeight_le ht (by rwa [← HT_eq b hT])
    (by rwa [← HT_eq b hT]) q hr.1
  have he : N * D^2 = b.M := by
    unfold N D dualLength
    rw [M_eq b hT, ← rpow_mul_natCast hp.le, ← rpow_add hp]
    congr 1
    push_cast
    ring
  have hd' : |(i : ℝ) - saddlePoint X c q| ≤ D^2/128 := by
    refine hwin.trans ?_
    have hw' : 0 ≤ saddleWeight X q := by unfold saddleWeight; positivity
    linarith only [mul_le_mul hvd hw hw' hd.le]
  let y := 4*(i : ℝ)+c
  let z := 4*saddlePoint X c q+c
  have hy : 3*b.M ≤ y := by unfold y; linarith [(abs_le.mp hc).1]
  have hy' : 0 < y := by linarith
  have hz : 0 < z := by unfold z; linarith [(abs_le.mp hc).1]
  have hu : y+z ≤ 18*b.M := by unfold y z; linarith [(abs_le.mp hc).2]
  have eq : 4*X = (q : ℝ) * z^2 :=
    (div_eq_iff (pow_ne_zero 2 hz.ne')).mp (saddle_equation c hxp hqr)
  have hdiff : (q : ℝ) - 4*X/y^2 = q*4*((i : ℝ)-saddlePoint X c q)*(y+z)/y^2 := by
    rw [eq]
    have hyz : y-z = 4*((i : ℝ)-saddlePoint X c q) := by unfold y z; ring
    rw [show (q : ℝ)*4*((i : ℝ)-saddlePoint X c q) = q*(y-z) by rw [hyz]; ring]
    field_simp
    ring
  change |(q : ℝ) - 4*X/y^2| ≤ 1/16
  rw [hdiff, abs_div, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < (q : ℝ)*4),
    abs_of_pos (add_pos hy' hz), abs_of_pos (by positivity : 0 < y^2)]
  calc
    _ ≤ N*4*(D^2/128)*(18*b.M)/(3*b.M)^2 := by
      have hqN : (q : ℝ) ≤ N := hr.2
      gcongr
    _ = 1/16 := by
      rw [show N*4*(D^2/128) = b.M/32 by linarith only [he]]
      field_simp
      norm_num

theorem close_to_slope (hT : 4 ≤ T) (h₂ : 5*b.p ≤ 9*b.m)
    {X c : ℝ} (hx : b.H*T ≤ X) (hX : X ≤ 2*(b.H*T)) (hc : |c| ≤ 1)
    {q i : ℤ} (hq : q ∈ frequencies b X c) (hi : i ∈ central b X c q) :
    |(q : ℝ) - 4*X/(4*i+c)^2| ≤ 1/16 :=
  close_real b hT h₂ hx hX hc hq ((b.mem_indices i).mp (mem_filter.mp hi).1)
    (mem_filter.mp hi).2

theorem central_disjoint (hT : 4 ≤ T) (h₂ : 5*b.p ≤ 9*b.m)
    {X c : ℝ} (hx : b.H*T ≤ X) (hX : X ≤ 2*(b.H*T)) (hc : |c| ≤ 1) :
    Set.PairwiseDisjoint ↑(frequencies b X c) (central b X c) := by
  intro q hq r hr hne
  apply Finset.disjoint_left.mpr
  intro i hi hj
  have h₁ := abs_le.mp (close_to_slope b hT h₂ hx hX hc hq hi)
  have h₂' := abs_le.mp (close_to_slope b hT h₂ hx hX hc hr hj)
  have hq' : q < r+1 := by
    have : (q : ℝ) < r+1 := by linarith
    exact_mod_cast this
  have hr' : r < q+1 := by
    have : (r : ℝ) < q+1 := by linarith
    exact_mod_cast this
  omega

def quadraticSum (X c : ℝ) : ℂ :=
  ∑ q ∈ frequencies b X c, e (√(X*q)-c/4*q) * ∑ i ∈ central b X c q, e (quadratic X c q i)

theorem frequencies_card (hT : 4 ≤ T) (X c : ℝ) :
    ((frequencies b X c).card : ℝ) ≤ dualLength T b.p b.m := by
  classical
  have ht : 0 < T := by linarith
  have hn : 0 < dualLength T b.p b.m := by unfold dualLength; positivity
  rcases (frequencies b X c).eq_empty_or_nonempty with he | hs
  · simpa [he] using hn.le
  obtain ⟨q,hq⟩ := hs
  have h := (mem_Icc.mp (mem_filter.mp hq).1)
  have hp : 1 ≤ ⌊dualLength T b.p b.m⌋ := h.1.trans h.2
  have ha : (frequencies b X c).card ≤ (Icc 1 ⌊dualLength T b.p b.m⌋).card :=
    card_le_card (filter_subset _ _)
  refine (Nat.cast_le (α := ℝ) |>.mpr ha).trans ?_
  rw [card_Icc_cast hp, Int.cast_one, add_sub_cancel_right]
  exact Int.floor_le _

theorem quadratic_core (hT : 4 ≤ T) (h₁ : 4*b.m ≤ 3*b.p) (h₂ : 5*b.p ≤ 9*b.m)
    {X c : ℝ} (hx : b.H*T ≤ X) (hX : X ≤ 2*(b.H*T)) (hc : |c| ≤ 1) :
    ‖(∑ i ∈ core b X c, e (X/(4*i+c))) - quadraticSum b X c‖ ≤
      33280 * dualLength T b.p b.m := by
  have hcard := frequencies_card b hT X c
  unfold core quadraticSum
  rw [sum_biUnion (central_disjoint b hT h₂ hx hX hc), ← Finset.sum_sub_distrib]
  refine (norm_sum_le_of_le _ (fun q hq => local_quadratic b hT h₁ h₂ hx hX hc
    hq (filter_subset _ _) ?_)).trans ?_
  · intro i hi
    have hi' := (mem_filter.mp hi).2
    linarith [(abs_nonneg ((i : ℝ)-saddlePoint X c q))]
  rw [sum_const, nsmul_eq_mul]
  linarith

end GaussCircle.SmallH
