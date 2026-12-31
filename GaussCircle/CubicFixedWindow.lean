module

public import GaussCircle.CubicFixedScale
public import GaussCircle.CubicMultiplier
public import GaussCircle.CubicAbel

/-! The sieve needs only rescaled prefixes. The multiplier changes
by O(1/J) per step, so all of their moments follow by summing the
ordinary moments of initial segments on the same translated box. -/
set_option maxHeartbeats 1000000
@[expose] public noncomputable section
namespace GaussCircle.Cubic.Fixed
open MeasureTheory Smoothing Finset

variable {j J : ℕ} {K : ℝ}

theorem rescale_eq (hj : j ≤ J) (y : Point) :
    weyl J (Smoothing.rescale J (Dual.prefixWeight J j)) y =
      ∑ k ∈ range j, invWeight J k * wave (k+1) y := by
  have filt : (range J).filter (fun k => k < j) = range j := by
    ext k
    simp only [mem_filter,mem_range]
    omega
  have he : weyl J (Smoothing.rescale J (Dual.prefixWeight J j)) y =
      ∑ k ∈ range J, ((↑(boxVol J/2) : ℂ) * (if k < j then (1:ℂ) else 0) /
        multiplier J (k+1)) * wave (k+1) y :=
    Fin.sum_univ_eq_sum_range (fun k => ((↑(boxVol J/2) : ℂ) * (if k < j then (1:ℂ) else 0) /
      multiplier J (k+1)) * wave (k+1) y) J
  rw [he]
  simp only [mul_ite,mul_one,mul_zero,ite_div,zero_div,ite_mul,zero_mul,← sum_filter,
    filt,invWeight]

def localCost (K : ℝ) := (101:ℝ)^q * (2*K)

theorem localCost_ge (hk : 1 ≤ K) : 1 ≤ localCost K :=
  one_le_mul_of_one_le_of_one_le (Real.one_le_rpow (by norm_num) (by norm_num [q]))
    (by linarith)

theorem rescaled_tile (hJ : 0 < J) (hj : j ≤ J) (z : Point)
    (est : ∀ i ≤ J, (∫ y in tile J z, ‖plain i y‖^q) ≤ K*(J:ℝ)^(10/3:ℝ)) :
    (∫ y in tile J z, ‖weyl J (Smoothing.rescale J (Dual.prefixWeight J j)) y‖^q) ≤
      localCost K * (J:ℝ)^(10/3:ℝ) := by
  let f (i : ℕ) (y : Point) := ‖plain i y‖ ^ q
  have fi (i : ℕ) : IntegrableOn (f i) (tile J z) := integrable_plain J i z
  have si : IntegrableOn (fun y => ∑ i ∈ range J, f (i+1) y) (tile J z) :=
    integrable_finsetSum _ (fun i _ => fi _)
  have val (y : Point) :
      ‖weyl J (Smoothing.rescale J (Dual.prefixWeight J j)) y‖^q ≤
        (101:ℝ)^q * (f j y + (1/(J:ℝ)) * ∑ i ∈ range J, f (i+1) y) := by
    rw [rescale_eq hj]
    exact abel_pow hj hJ (by norm_num [q] : 1 ≤ q) (invWeight J)
      (fun k => wave (k+1) y) (fun _ hi => invWeight_le hi) (fun _ hi => invWeight_step hi)
  have ai : IntegrableOn (fun y => f j y + (1/(J:ℝ)) * ∑ i ∈ range J, f (i+1) y)
      (tile J z) := (fi j).add (si.const_mul _)
  refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => by positivity)
    (ai.const_mul ((101:ℝ)^q)) (Filter.Eventually.of_forall val)).trans ?_
  rw [integral_const_mul, integral_add (fi j) (si.const_mul _),integral_const_mul,
    integral_finsetSum _ (fun i _ => fi _)]
  have sum : (∑ i ∈ range J, ∫ y in tile J z, f (i+1) y) ≤
      (J:ℝ)*(K*(J:ℝ)^(10/3:ℝ)) := by
    refine (sum_le_sum (s := range J) (fun i hi => est (i+1) (mem_range.mp hi))).trans_eq ?_
    rw [sum_const,card_range,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_left (add_le_add (est j hj)
    (mul_le_mul_of_nonneg_left sum (by positivity : 0 ≤ 1/(J:ℝ))))
      (by positivity : 0 ≤ (101:ℝ)^q)).trans_eq ?_
  unfold localCost
  field_simp
  ring

theorem scaled (src : Estimate) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {T p m : ℝ}, 1 ≤ T → 9/14 ≤ p → m ≤ m₀ p →
      let J := Dual.cubicLength T p m
      ∀ j : ℕ, j ∈ Icc 1 J →
        (∫ y in window (radiusConstant*T^(-lam p m)),
          ‖weyl J (Smoothing.rescale J (Dual.prefixWeight J j)) y‖^q) ≤
            boxVol J * (K*T^(cost p m)) * (J:ℝ)^q := by
  obtain ⟨K,hk,h⟩ := src
  refine ⟨loss (localCost K), loss_ge (localCost_ge hk), ?_⟩
  intro T p m ht lo mh J j hj
  obtain ⟨jp,_,jle⟩ := Dual.cubic_bounds ht lo mh
  apply scale ht jp jle (localCost_ge hk)
  exact fun z => rescaled_tile jp (mem_Icc.mp hj).2 z (fun _ hi => prefix_bound hk h hi z)

end GaussCircle.Cubic.Fixed
