/-
Adapted from Marcin Bartosiak's gauss-circle-23-74 (Apache-2.0).
Modified imports, namespaces and statements. See PairProvenance.md.
-/
module

public import GaussCircle.Dual.PairEliminate
set_option maxHeartbeats 1400000
@[expose] public noncomputable section
namespace GaussCircle.Dual.Pair
open Real Finset

/-- At fixed h,h',k this centers every admissible denominator in one
    interval of length O(U err/r), uniformly in the denominator itself. -/
theorem denominator_window {U r q p k u err : ℝ} (up : 0 < U) (rp : 0 < r)
    (qp : 0 < q) (pp : 0 < p) (qu : q ≤ 2*U) (pu : p ≤ 2*U)
    (diff : p=q+k) (kl : r*U ≤ k) (ep : 0 ≤ err) (thin : err ≤ r/4)
    (close : |q/p*u-1| ≤ err) :
    r/4 ≤ u-1 ∧ |q-k/(u-1)| ≤ 8*U*err/r := by
  have id : q*(u-1)-k=p*(q/p*u-1) := by field_simp; linarith only [diff]
  have residue : |q*(u-1)-k| ≤ 2*U*err := by
    rw [id,abs_mul,abs_of_pos pp]
    exact mul_le_mul pu close (abs_nonneg _) (by positivity)
  have low := (abs_le.mp residue).1
  have budget := mul_le_mul_of_nonneg_left thin (by positivity : 0 ≤ 2*U)
  have lower : r/4 ≤ u-1 := by
    apply (le_of_mul_le_mul_left (a:=q) _ qp)
    have a := mul_le_mul_of_nonneg_right qu (by positivity : 0 ≤ r/4)
    linarith only [low,budget,kl,a]
  have dp : 0 < u-1 := (div_pos rp (by norm_num)).trans_le lower
  refine ⟨lower,?_⟩
  rw [sub_div' dp.ne']
  rw [abs_div,abs_of_pos dp]
  apply (div_le_iff₀ dp).mpr
  apply residue.trans
  have pos : 0 ≤ 8*U*err/r := by positivity
  calc 2*U*err = (8*U*err/r)*(r/4) := by field_simp; ring
       _ ≤ _ := mul_le_mul_of_nonneg_left lower pos

/-- Convert the two errors in (4.7) using the actual retuned tolerances.
    No printed power of T from the published choice of J is used. -/
theorem elimination_price {U ρ j r k p δ F E A B C : ℝ} (up : 0 < U)
    (ρp : 0 < ρ) (jp : 0 < j) (rp : 0 < r) (r₂ : r ≤ 2) (pp : 0 ≤ p)
    (pu : p ≤ 2*U) (kl : r*U ≤ k) (_fp : 0 ≤ F) (_ep : 0 ≤ E)
    (bp : 0 ≤ B) (cp : 0 ≤ C)
    (ru : r ≤ A*(U^6/(ρ*j^6))) (size : |δ| ≤ E*(U^5/(ρ*j^5)))
    (fifth : F ≤ B*(ρ/U^5)) :
    let b := U^5/(ρ*j^5)
    C/j^4+(10/7:ℝ)*F*(512*(p+p^2/k)*δ^2) ≤
      (C*A+8192*B*E^2)*(ρ*b^2/(U^4*r)) := by
  intro b
  have kp := (mul_pos rp up).trans_le kl
  have bpos : 0 < b := div_pos (pow_pos up _) (mul_pos ρp (pow_pos jp _))
  have er : C/j^4 ≤ (C*A)*(ρ*b^2/(U^4*r)) := by
    have eq : (1/j^4)/(ρ*b^2/(U^4*r)) = r/(U^6/(ρ*j^6)) := by
      dsimp [b]; field_simp
    have ap : 0 < U^6/(ρ*j^6) := by positivity
    have h := (div_le_iff₀ ap).mpr ru
    rw [← eq,div_le_iff₀ (by positivity : 0 < ρ*b^2/(U^4*r))] at h
    calc C/j^4 = C*(1/j^4) := by ring
         _ ≤ C*(A*(ρ*b^2/(U^4*r))) := mul_le_mul_of_nonneg_left h cp
         _ = _ := by ring
  have kbd : p^2/k ≤ 4*U/r := by
    rw [div_le_iff₀ kp]
    calc p^2 ≤ (2*U)^2 := pow_le_pow_left₀ pp pu 2
         _ = (4*U/r)*(r*U) := by field_simp; ring
         _ ≤ _ := mul_le_mul_of_nonneg_left kl (by positivity)
  have pbd : p ≤ 4*U/r := (le_div_iff₀ rp).mpr (calc
    p*r ≤ (2*U)*2 := mul_le_mul pu r₂ rp.le (by positivity)
    _ = _ := by ring)
  have geom : p+p^2/k ≤ 8*U/r := by linear_combination kbd+pbd
  have sq : δ^2 ≤ (E*b)^2 := by rw [← sq_abs δ]; exact pow_le_pow_left₀ (abs_nonneg _) size 2
  have err := mul_le_mul (mul_le_mul_of_nonneg_left fifth (by norm_num : (0:ℝ)≤10/7))
    (mul_le_mul (mul_le_mul_of_nonneg_left geom (by norm_num : (0:ℝ)≤512)) sq (sq_nonneg _) (by positivity))
    (by positivity) (by positivity)
  apply (add_le_add er err).trans
  have bound : (10/7:ℝ)*8192/2 ≤ 8192 := by norm_num
  have aux := mul_le_mul_of_nonneg_right bound (show 0 ≤ B*E^2*(ρ*b^2/(U^4*r)) by positivity)
  calc _ = (C*A)*(ρ*b^2/(U^4*r)) + ((10/7:ℝ)*8192/2)*(B*E^2*(ρ*b^2/(U^4*r))) := by
             field_simp; ring
       _ ≤ _ := by linarith only [aux]

def shiftAmplitude (T k n : ℝ) := 16384*n^2*k^7/(25*T)
def shiftRoot (T k n : ℝ) := (shiftAmplitude T k n)^(1/9:ℝ)
def predictedShift (T k n h : ℝ) := (h^(1/9:ℝ)+shiftRoot T k n)^9-h

theorem root_amplitude {T k n : ℝ} (tp : 0 < T) (kp : 0 < k) (np : 0 < n) :
    (5/128:ℝ)*√T*k^(-(7/2):ℝ)*(shiftRoot T k n)^(9/2:ℝ)=n := by
  let A := shiftAmplitude T k n
  have ap : 0 < A := by dsimp [A,shiftAmplitude]; positivity
  have root : (shiftRoot T k n)^(9/2:ℝ)=√A := by
    change (A^(1/9:ℝ))^(9/2:ℝ)=_
    rw [← Real.rpow_mul ap.le,show (1/9:ℝ)*(9/2)=1/2 by norm_num,Real.sqrt_eq_rpow]
  rw [root]
  have K : (k^(-(7/2):ℝ))^2 = (k^7)⁻¹ := by
    rw [← Real.rpow_mul_natCast kp.le,show -(7/2:ℝ)*(2:ℕ)=-(7:ℝ) by norm_num,
      Real.rpow_neg kp.le]; norm_num
  have sq : ((5/128:ℝ)*√T*k^(-(7/2):ℝ)*√A)^2 = n^2 := by
    rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt tp.le,Real.sq_sqrt ap.le,K]
    dsimp [A,shiftAmplitude]; field_simp; ring
  have pos : 0 ≤ (5/128:ℝ)*√T*k^(-(7/2):ℝ)*√A := by positivity
  nlinarith only [sq,pos,np]

theorem normalized_phase {T k n h h' : ℝ} (tp : 0 < T) (kp : 0 < k)
    (np : 0 < n) (hp : 0 < h) (ht : 0 < h') (ord : 1 ≤ (h'/h)^(1/9:ℝ)) :
    let x := (h'/h)^(1/9:ℝ)-1
    let y := shiftRoot T k n/h^(1/9:ℝ)
    eliminatedPhase T h h' k/n = (x/y)^(9/2:ℝ) ∧
      h*(1+x)^9=h' ∧ h*(1+y)^9=h+predictedShift T k n h := by
  intro x y
  let z := shiftRoot T k n
  let H := h^(1/9:ℝ)
  let w := h'^(1/9:ℝ)-H
  have zp : 0 < z := by dsimp [z,shiftRoot,shiftAmplitude]; positivity
  have Hpos : 0 < H := Real.rpow_pos_of_pos hp _
  have Hpow : H^9=h := by dsimp [H]; rw [← Real.rpow_mul_natCast hp.le]; norm_num
  have xp : 0 ≤ x := sub_nonneg.mpr ord
  have id : H*x=w := by dsimp [x,w,H]; rw [Real.div_rpow ht.le hp.le]; field_simp
  have wn : 0 ≤ w := id ▸ mul_nonneg Hpos.le xp
  have eq : x/y=w/z := by change x/(z/H)=w/z; rw [← id]; field_simp
  have factor := root_amplitude tp kp np
  let B := (5/128:ℝ)*√T*k^(-(7/2):ℝ)
  change B*z^(9/2:ℝ)=n at factor
  refine ⟨?_,?_,?_⟩
  · rw [eq,Real.div_rpow wn zp.le,div_eq_div_iff np.ne' (Real.rpow_pos_of_pos zp (9/2:ℝ)).ne']
    change (B*w^(9/2:ℝ))*z^(9/2:ℝ)=w^(9/2:ℝ)*n
    rw [← factor]; ring
  · change h*(1+((h'/h)^(1/9:ℝ)-1))^9=h'
    rw [show 1+((h'/h)^(1/9:ℝ)-1)=(h'/h)^(1/9:ℝ) by ring,← Real.rpow_mul_natCast (div_pos ht hp).le]
    norm_num; field_simp
  · change h*(1+z/H)^9=h+((H+z)^9-h)
    rw [← Hpow,← mul_pow,show H*(1+z/H)=H+z by field_simp]; ring

theorem root_power_distance {t a : ℝ} (tp : 0 ≤ t) (ha : 1 ≤ a) :
    |t-1| ≤ |t^a-1| := by
  by_cases h : 1 ≤ t
  · have pow : t ≤ t^a := by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le h ha
    rw [abs_of_nonneg (by linarith : 0 ≤ t-1),abs_of_nonneg (by linarith : 0 ≤ t^a-1)]
    linarith only [pow]
  · have h' := le_of_not_ge h
    have pow : t^a ≤ t := Real.rpow_le_self_of_le_one tp h' ha
    rw [abs_of_nonpos (by linarith : t-1 ≤ 0),abs_of_nonpos (by linarith : t^a-1 ≤ 0)]
    linarith only [pow]

/-- Invert a relative phase error before taking the ninth power. Here x
    and y are additive ninth-root increments divided by h^(1/9). -/
theorem inverse_ninth_window {x y n P τ r A h : ℝ} (xp : 0 ≤ x) (xu : x ≤ 1) (yp : 0 < y)
    (np : 0 < n) (hp : 0 ≤ h) (rp : 0 < r) (ap : 0 ≤ A) (tp : 0 ≤ τ) (small : τ ≤ 1/2)
    (size : x ≤ A*r) (phase : P/n=(x/y)^(9/2:ℝ)) (close : |P-n| ≤ n*τ) :
    |h*(1+x)^9-h*(1+y)^9| ≤ 9*3^8*h*(2*A*r*τ) := by
  have ratio := root_power_distance (div_nonneg xp yp.le) (by norm_num : (1:ℝ)≤9/2)
  rw [← phase] at ratio
  have hdiv : |P/n-1| ≤ τ := by
    rw [show P/n-1=(P-n)/n by field_simp,abs_div,abs_of_pos np,div_le_iff₀ np]
    exact close.trans_eq (mul_comm ..)
  have relative : |x-y| ≤ y*τ := by
    have h := ratio.trans hdiv
    rw [show x/y-1=(x-y)/y by field_simp,abs_div,abs_of_pos yp,div_le_iff₀ yp] at h
    simpa only [mul_comm] using h
  have yb : y ≤ 2*x := by
    have lo := (abs_le.mp relative).1
    nlinarith only [lo,mul_le_mul_of_nonneg_left small yp.le]
  have y2 : y ≤ 2 := by linarith
  have dist : |x-y| ≤ 2*A*r*τ := relative.trans (mul_le_mul_of_nonneg_right
    (yb.trans (by linarith only [size])) tp)
  let a := 1+x
  let b := 1+y
  have a0 : 0 ≤ a := by dsimp [a]; positivity
  have b0 : 0 ≤ b := by dsimp [b]; positivity
  have a3 : a ≤ 3 := by dsimp [a]; linarith only [xu]
  have b3 : b ≤ 3 := by dsimp [b]; linarith only [y2]
  let G := ∑ i ∈ Finset.range 9, a^i*b^(8-i)
  have power : a^9-b^9=(a-b)*G := by dsimp [G]; simp [Finset.sum_range_succ]; ring
  have gb : G ≤ 9*3^8 := by
    calc G ≤ ∑ _i ∈ Finset.range 9, (3:ℝ)^8 := by
               apply Finset.sum_le_sum; intro i hi
               have bound := Finset.mem_range.mp hi
               calc _ ≤ (3:ℝ)^i*3^(8-i) := by gcongr
                    _ = _ := by rw [← pow_add]; congr 1; omega
         _ = _ := by simp
  have gn : 0 ≤ G := Finset.sum_nonneg (fun _ _ ↦ by positivity)
  change |h*a^9-h*b^9| ≤ _
  rw [← mul_sub,power,abs_mul,abs_mul,abs_of_nonneg hp,abs_of_nonneg gn,
      show a-b=x-y by dsimp [a,b]; ring]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul dist gb gn (by positivity)) hp).trans_eq
  ring

end GaussCircle.Dual.Pair
