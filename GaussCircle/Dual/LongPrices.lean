module

public import GaussCircle.Dual.LongLength

/-! Costs of the two sieves at the longer length. Only the terms containing Δ or J change. -/
set_option maxHeartbeats 1500000
@[expose] public noncomputable section
namespace GaussCircle.Dual.Longer
open Finset Wang

theorem bracket {T p m η L A B : ℝ} (ht : 1 ≤ T) (hl : 0.639 ≤ p)
    (hu : p ≤ 9/14) (hm : m ≤ 1/2) (he : 0 ≤ η)
    (hal : T^(2*p-1)/2 ≤ L) (ha : 0 < A) (hb : 0 ≤ B)
    (hpairs : B ≤ A*T^(2*p-1+η)) :
    Size T (Sieve.discreteTerms (longLength T p m) (D T p m) (longDelta T p m) B L)
      (bracketConstant A) (sieveExponent p m-p/2+η) := by
  let J := longLength T p m
  have ht' : 0 < T := by linarith
  have h₁ := ratio_size ht' hal ha hb hpairs
  have h₂ : Size T (D T p m) fifthConstant (d₅ p m) :=
    ⟨by unfold D; positivity, by norm_num [fifthConstant], (width_eq ht' p m).le⟩
  have h₃ : Size T (longDelta T p m) deltaConstant (d₆L p) :=
    ⟨by unfold longDelta D'; positivity,by norm_num [deltaConstant],long_delta_bound ht (by linarith) hu hm⟩
  have h₄ : 1 * T^((ξL p-m)*6) ≤ (J:ℝ)^6 := by
    rw [one_mul, Real.rpow_mul ht'.le, Real.rpow_ofNat]
    exact pow_le_pow_left₀ (by positivity) (long_bounds ht (by linarith) hm).2.1 6
  have h30 := (h₂.mul h₁ ht').pow ht' (by norm_num : (0:ℝ) ≤ 1/30)
  have h22 := ((h₃.pow ht' (by norm_num : (0:ℝ) ≤ 5/6)).mul h₁ ht').pow ht'
    (by norm_num : (0:ℝ) ≤ 1/22)
  have h42 := ((((h₂.mul h₃ ht').mul h₁ ht').div_lower ht' (by norm_num) h₄)).pow ht'
    (by norm_num : (0:ℝ) ≤ 1/42)
  have hj : (D T p m * longDelta T p m * B) / ((J:ℝ)^6 * L^2) =
      (D T p m * longDelta T p m * (B/L^2)) / (J:ℝ)^6 := by ring
  unfold Sieve.discreteTerms
  rw [hj, mul_div_assoc (D T p m) B, mul_div_assoc ((longDelta T p m)^(5/6:ℝ)) B]
  refine ((h30.weaken ht ?_).add (h22.weaken ht ?_)).add (h42.weaken ht ?_)
  · have h := (le_max_left ((1+9*p+5*m)/30) ((1+9*p+5*d₆L p/6)/22)).trans
      (le_max_left _ (max ((1+10*p+11*m)/42) (ξL p-p/2)))
    unfold d₅ sieveExponent
    linarith
  · have h := (le_max_right ((1+9*p+5*m)/30) ((1+9*p+5*d₆L p/6)/22)).trans
      (le_max_left _ (max ((1+10*p+11*m)/42) (ξL p-p/2)))
    unfold sieveExponent
    linarith
  · have h := (le_max_left ((1+10*p+11*m)/42) (ξL p-p/2)).trans
      (le_max_right (max ((1+9*p+5*m)/30) ((1+9*p+5*d₆L p/6)/22)) _)
    unfold sieveExponent d₅ d₆L at *
    linarith

theorem price {T p m η L A B C : ℝ} {H : ℕ} (ht : 1 ≤ T)
    (hl : 0.639 ≤ p) (hu : p ≤ 9/14) (hml : 0.4946 ≤ m) (hm : m ≤ 1/2) (he : 0 ≤ η)
    (hh : (H:ℝ) = T^(h p m)) (hal : T^(2*p-1)/2 ≤ L) (hlu : L ≤ 3*T^(2*p-1))
    (ha : 0 < A) (hc : 0 < C) (hb : 0 ≤ B) (hpairs : B ≤ A*T^(2*p-1+η)) :
    let J := longLength T p m
    T^(m-h p m-p/2) *
      (2*(H:ℝ)*J + variationConstant * cost J (D T p m) (D' T p m) η C B L/J) ≤
      rowConstant A C η * T^(sieveExponent p m + 2*η) := by
  intro J
  have ht' : 0 < T := by linarith
  have hj := long_bounds ht (by linarith : 0.6255 ≤ p) hm
  have hj' : 0 < (J:ℝ) := by exact_mod_cast (show 0 < J from hj.1)
  have hu' : Size T (J:ℝ) 2 (ξL p-m) := ⟨hj'.le,by norm_num,hj.2.2⟩
  have hv := (hu'.weaken ht (show ξL p-m ≤ 1 by unfold ξL; linarith)).pow ht' he
  have hH : Size T (H:ℝ) 1 (h p m) :=
    ⟨Nat.cast_nonneg _,by norm_num,by rw [one_mul,hh]⟩
  have hL : Size T L 3 (2*p-1) := ⟨le_trans (by positivity) hal,by norm_num,hlu⟩
  have ha₁ := ((hH.mul hu' ht').apply_constant (by norm_num : (0:ℝ) < 2))
  have ha₂ := bracket ht hl hu hm he hal ha hb hpairs
  have hvc : 0 < variationConstant := by unfold variationConstant; positivity
  have ha₃ := ((hv.mul (hL.mul ha₂ ht') ht').apply_constant hc).apply_constant hvc
  have eq : variationConstant * cost J (D T p m) (D' T p m) η C B L/J =
      variationConstant * (C*((J:ℝ)^η*(L*Sieve.discreteTerms J (D T p m) (longDelta T p m) B L))) := by
    have cancel (z : ℝ) : variationConstant * (C*(J:ℝ)^η*J*L*z)/J =
        variationConstant * (C*((J:ℝ)^η*(L*z))) := by field_simp
    exact cancel _
  rw [eq, mul_assoc 2 (H:ℝ)]
  have hcost : ξL p-p/2 ≤ sieveExponent p m :=
    (le_max_right _ _).trans (le_max_right _ _)
  let e := sieveExponent p m + 2*η - (m-h p m-p/2)
  have he₁ : h p m + (ξL p-m) ≤ e := by unfold e; linarith
  have he₂ : 1*η + (2*p-1 + (sieveExponent p m-p/2+η)) ≤ e := by unfold e h; linarith
  have hsum := (ha₁.weaken ht he₁).add (ha₃.weaken ht he₂)
  exact ((hsum.scale ht' (m-h p m-p/2)).weaken ht (by unfold e; linarith)).le

theorem two_terms {T p m η L A B : ℝ} (ht : 1 ≤ T) (hl : 0.6255 ≤ p)
    (hu : p ≤ 9/14) (hm : m ≤ 1/2) (he : 0 ≤ η)
    (hal : T^(2*p-1)/2 ≤ L) (ha : 0 < A) (hb : 0 ≤ B)
    (hpairs : B ≤ A*T^(2*p-1+η)) :
    Size T (terms (D T p m) (longDelta T p m) B L) (factor A) (wangExponent p m-p/2+η) := by
  have ht' : 0 < T := by linarith
  have h₁ := ratio_size ht' hal ha hb hpairs
  have h₂ : Size T (D T p m) fifthConstant (d₅ p m) :=
    ⟨by unfold D; positivity, by norm_num [fifthConstant], (width_eq ht' p m).le⟩
  have h₃ : Size T (longDelta T p m) deltaConstant (d₆L p) :=
    ⟨by unfold longDelta D'; positivity,by norm_num [deltaConstant],long_delta_bound ht hl hu hm⟩
  have h30 := ((h₃.mul h₂ ht').mul h₁ ht').pow ht' (by norm_num : (0:ℝ) ≤ 1/30)
  have h20 := (h₃.mul h₁ ht').pow ht' (by norm_num : (0:ℝ) ≤ 1/20)
  refine (h30.weaken ht ?_).add (h20.weaken ht ?_)
  · have hi : (1+4*p+5*m+6*ξL p)/30 ≤ wangExponent p m :=
      (le_max_left _ _).trans (le_max_left _ _)
    unfold d₅ d₆L
    linarith
  · have hi : (1+3*p+6*ξL p)/20 ≤ wangExponent p m :=
      (le_max_right _ _).trans (le_max_left _ _)
    unfold d₆L
    linarith

theorem normalized {T p m η L A B C : ℝ} {H : ℕ} (ht : 1 ≤ T)
    (hl : 0.6255 ≤ p) (hu : p ≤ 9/14) (hm : m ≤ 1/2) (he : 0 ≤ η)
    (hhm : 1/12 ≤ h p m) (hh : (H:ℝ) = T^(h p m)) (hal : T^(2*p-1)/2 ≤ L) (hlu : L ≤ 3*T^(2*p-1))
    (ha : 0 < A) (hc : 0 < C) (hb : 0 ≤ B) (hpairs : B ≤ A*T^(2*p-1+η)) :
    let J := longLength T p m
    T^(m-h p m-p/2) *
      (2*(H:ℝ)*J + variationConstant * (C*(J:ℝ)^η*J*L*terms (D T p m) (longDelta T p m) B L)/J) ≤
      constant A C η * T^(wangExponent p m + 2*η) := by
  intro J
  have ht' : 0 < T := by linarith
  have hj := long_bounds ht hl hm
  have hj' : 0 < (J:ℝ) := by exact_mod_cast (show 0 < J from hj.1)
  have hu' : Size T (J:ℝ) 2 (ξL p-m) := ⟨hj'.le,by norm_num,hj.2.2⟩
  have hH : Size T (H:ℝ) 1 (h p m) :=
    ⟨Nat.cast_nonneg _,by norm_num,by rw [one_mul,hh]⟩
  have hL : Size T L 3 (2*p-1) := ⟨le_trans (by positivity) hal,by norm_num,hlu⟩
  have h₁ := (hH.mul hu' ht').apply_constant (by norm_num : (0:ℝ) < 2)
  have h₂ := two_terms ht hl hu hm he hal ha hb hpairs
  have hvc : 0 < variationConstant := by unfold variationConstant; positivity
  have hv := (hu'.weaken ht (show ξL p-m ≤ 1 by unfold ξL; unfold h at hhm; linarith)).pow ht' he
  have h₃ := ((hv.mul (hL.mul h₂ ht') ht').apply_constant hc).apply_constant hvc
  have cancel (z : ℝ) : variationConstant * (C*(J:ℝ)^η*J*L*z)/J =
      variationConstant * (C*((J:ℝ)^η*(L*z))) := by field_simp
  rw [cancel, mul_assoc 2 (H:ℝ)]
  have hcost : ξL p-p/2 ≤ wangExponent p m := le_max_right _ _
  let e := wangExponent p m + 2*η - (m-h p m-p/2)
  have he₁ : h p m + (ξL p-m) ≤ e := by unfold e; linarith
  have he₂ : 1*η + (2*p-1 + (wangExponent p m-p/2+η)) ≤ e := by unfold e h; linarith
  have hsum := (h₁.weaken ht he₁).add (h₃.weaken ht he₂)
  exact ((hsum.scale ht' (m-h p m-p/2)).weaken ht (by unfold e; linarith)).le

end GaussCircle.Dual.Longer
