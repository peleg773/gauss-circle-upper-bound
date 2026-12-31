/-
Adapted from Marcin Bartosiak's gauss-circle-23-74 (Apache-2.0).
Modified imports, namespaces and statements. See PairProvenance.md.
-/
module

public import GaussCircle.Dual.PairGeometry
set_option maxHeartbeats 1400000
@[expose] public noncomputable section
namespace GaussCircle.Dual.Pair
open Real Finset

def fifth (T : ℝ) (s : ℕ × ℕ) : ℝ :=
  (7/256)*Real.sqrt (T*s.1)*(s.2:ℝ)^(-9/2:ℝ)

def fourth (T : ℝ) (s : ℕ × ℕ) : ℝ := coeffs T 0 s 3

theorem fifth_ordinate {T : ℝ} (tp : 0 < T) (s : ℕ × ℕ) (qs : 0 < (s.2:ℝ)) :
    fifth T s = 7/256 * ordinate T s 5 := by
  unfold fifth ordinate amplitude
  rw [Real.sqrt_mul (by positivity : 0 ≤ T*s.1),Real.sqrt_eq_rpow (s.2:ℝ),
    show (-9/2:ℝ) = 1/2-5 by norm_num,Real.rpow_sub qs,Real.rpow_ofNat]
  ring

theorem fourth_fifth (T : ℝ) (s : ℕ × ℕ) (qs : 0 < (s.2:ℝ)) :
    fourth T s = -(10/7:ℝ)*s.2*fifth T s := by
  unfold fourth fifth
  norm_num [coeffs,amplitude]
  rw [Real.sqrt_eq_rpow (s.2:ℝ),
    show (-(9/2):ℝ) = 1/2-5 by norm_num, Real.rpow_sub qs,Real.rpow_ofNat]
  field_simp
  ring

/-- Quadratic remainder for the fractional power in CGZZ (4.7).
    Writing the increment as twice the square-root shift plus its square
    proves the estimate uniformly on both sides of zero. -/
theorem nine_halves_remainder {x : ℝ} (small : |x| ≤ 1/2) :
    |(1+x)^(9/2:ℝ)-1-(9/2:ℝ)*x| ≤ 512*x^2 := by
  have xp : 0 ≤ 1+x := by linarith only [(abs_le.mp small).1]
  let z := √(1+x)-1
  have sq := Real.sq_sqrt xp
  have product : z*(√(1+x)+1)=x := by dsimp [z]; nlinarith only [sq]
  have inc : x=2*z+z^2 := by dsimp [z]; nlinarith only [sq]
  have az : |z| ≤ |x| := by
    rw [← product,abs_mul,abs_of_nonneg (by positivity : 0 ≤ √(1+x)+1)]
    exact le_mul_of_one_le_right (abs_nonneg _) (by linarith only [Real.sqrt_nonneg (1+x)])
  have unit : |z| ≤ 1 := az.trans (by linarith only [small])
  have power : (1+x)^(9/2:ℝ) = (1+z)^9 := by
    rw [show 1+z=√(1+x) by dsimp [z]; ring,Real.sqrt_eq_rpow,← Real.rpow_mul_natCast xp]
    norm_num
  have hor (a y B : ℝ) (hy : |y| ≤ B) :
      |a+z*y| ≤ |a|+B := by
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    exact add_le_add le_rfl ((mul_le_mul_of_nonneg_right unit (abs_nonneg y)).trans (by simpa using hy))
  let P := (63/2:ℝ)+z*(84+z*(126+z*(126+z*(84+z*(36+z*(9+z))))))
  have last : |9+z| ≤ 10 := (abs_add_le _ _).trans (by norm_num; linarith only [unit])
  have h₆ := hor 36 _ _ last
  have h₅ := hor 84 _ _ h₆
  have h₄ := hor 126 _ _ h₅
  have h₃ := hor 126 _ _ h₄
  have h₂ := hor 84 _ _ h₃
  have h₁ := hor (63/2) _ _ h₂
  have bound : |P| ≤ 512 := by dsimp only [P]; exact h₁.trans (by norm_num)
  have eq : (1+z)^9-1-(9/2:ℝ)*x=z^2*P := by rw [inc]; dsimp only [P]; ring
  rw [power,eq,abs_mul,abs_pow,mul_comm 512,← sq_abs x]
  exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg z) az 2) bound (abs_nonneg P) (sq_nonneg _)

/-- The two linear terms agree even when the frequency difference is
    much smaller than the individual denominators. -/
theorem winding_cancellation {p q k δ : ℝ} (qp : 0 ≤ q) (kp : 0 < k)
    (diff : p=q+k) (small : |δ| ≤ 1/2) (scaled : |p/k*δ| ≤ 1/2) :
    |p*(1+δ)^(9/2:ℝ)-q-k*(1+p/k*δ)^(9/2:ℝ)| ≤
      512*(p+p^2/k)*δ^2 := by
  have pp : 0 ≤ p := by linarith only [diff,kp,qp]
  have scaledId : k*(p/k*δ)=p*δ := by field_simp
  let g := fun x : ℝ ↦ (1+x)^(9/2:ℝ)-1-(9/2:ℝ)*x
  have id : p*(1+δ)^(9/2:ℝ)-q-k*(1+p/k*δ)^(9/2:ℝ) = p*g δ-k*g (p/k*δ) := by
    dsimp only [g]; linear_combination diff-(9/2:ℝ)*scaledId
  rw [id]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg pp,abs_of_pos kp]
  apply (add_le_add (mul_le_mul_of_nonneg_left (nine_halves_remainder small) pp)
    (mul_le_mul_of_nonneg_left (nine_halves_remainder scaled) kp.le)).trans_eq
  field_simp

def primeRoot (s t : ℕ × ℕ) : ℝ := ((t.1:ℝ)/s.1)^(1/9:ℝ)
def relativeRootError (s t : ℕ × ℕ) : ℝ := ((s.2:ℝ)/t.2)*primeRoot s t-1

theorem fifth_prime_ratio {T : ℝ} (tp : 0 < T) (s t : ℕ × ℕ)
    (hs : 0 < (s.1:ℝ)) (ht : 0 < (t.1:ℝ)) (qs : 0 < (s.2:ℝ)) (qt : 0 < (t.2:ℝ)) :
    fifth T t = fifth T s*(1+relativeRootError s t)^(9/2:ℝ) := by
  have root : 1+relativeRootError s t=((s.2:ℝ)/t.2)*primeRoot s t := by
    dsimp [relativeRootError]; ring
  have hp := div_pos ht hs
  have qp := div_pos qs qt
  have rp : 0 < primeRoot s t := Real.rpow_pos_of_pos hp _
  rw [root,Real.mul_rpow qp.le rp.le]
  unfold primeRoot
  rw [← Real.rpow_mul hp.le,show (1/9:ℝ)*(9/2)=1/2 by norm_num,← Real.sqrt_eq_rpow,
    Real.sqrt_div ht.le _,Real.div_rpow qs.le qt.le]
  have flip := Real.rpow_neg qt.le (9/2:ℝ)
  unfold fifth
  rw [Real.sqrt_mul tp.le,Real.sqrt_mul tp.le]
  rw [show (-9/2:ℝ)=-(9/2:ℝ) by ring,flip]
  rw [Real.rpow_neg qs.le]
  field_simp [(Real.sqrt_pos.mpr hs).ne', (Real.rpow_pos_of_pos qt (9/2:ℝ)).ne',
    (Real.rpow_pos_of_pos qs (9/2:ℝ)).ne']

theorem prime_gap_identity {q p k u : ℝ} (pp : 0 < p) (kp : 0 < k) (diff : p=q+k) :
    1+p/k*(q/p*u-1)=q/k*(u-1) := by
  field_simp; linarith only [diff]

/-- This expression in the integer triple h,h',k is independent of the
    unknown first denominator. It is the left side in CGZZ (4.7). -/
def eliminatedPhase (T h h' k : ℝ) :=
  (5/128:ℝ)*√T*k^(-(7/2):ℝ)*(h'^(1/9:ℝ)-h^(1/9:ℝ))^(9/2:ℝ)

theorem eliminated_factor {T : ℝ} (tp : 0 < T) (s t : ℕ × ℕ)
    (hs : 0 < (s.1:ℝ)) (ht : 0 < (t.1:ℝ)) (qs : 0 < (s.2:ℝ))
    (qt : 0 < (t.2:ℝ)) {k : ℝ} (kp : 0 < k) (diff : (t.2:ℝ)=s.2+k)
    (u1 : 1 ≤ primeRoot s t) :
    eliminatedPhase T s.1 t.1 k =
      (10/7:ℝ)*fifth T s*k*(1+(t.2:ℝ)/k*relativeRootError s t)^(9/2:ℝ) := by
  let u := primeRoot s t
  have rootpos := Real.rpow_pos_of_pos hs (1/9:ℝ)
  have root : (t.1:ℝ)^(1/9:ℝ)-(s.1:ℝ)^(1/9:ℝ)=(s.1:ℝ)^(1/9:ℝ)*(u-1) := by
    dsimp only [u,primeRoot]; rw [Real.div_rpow ht.le hs.le]; field_simp
  have gap := prime_gap_identity (u:=u) qt kp diff
  change 1+(t.2:ℝ)/k*relativeRootError s t=(s.2:ℝ)/k*(u-1) at gap
  have up : 0 ≤ u-1 := sub_nonneg.mpr u1
  have p := div_pos qs kp
  have kpower : k^(-(7/2):ℝ) = k/k^(9/2:ℝ) := by
    calc _ = k^((1:ℝ)-9/2) := by norm_num
         _ = _ := by rw [Real.rpow_sub kp,Real.rpow_one]
  unfold eliminatedPhase fifth
  rw [gap,root,Real.mul_rpow rootpos.le up,Real.mul_rpow p.le up,
    ← Real.rpow_mul hs.le,show (1/9:ℝ)*(9/2)=1/2 by norm_num,← Real.sqrt_eq_rpow,
    Real.sqrt_mul tp.le,Real.div_rpow qs.le kp.le,kpower,show (-9/2:ℝ)=-(9/2:ℝ) by ring,
    Real.rpow_neg qs.le]
  field_simp [(Real.rpow_pos_of_pos qs (9/2:ℝ)).ne',(Real.rpow_pos_of_pos kp (9/2:ℝ)).ne']; ring

theorem eliminated_winding_error {T tol : ℝ} (tp : 0 < T) (s t : ℕ × ℕ)
    (hs : 0 < (s.1:ℝ)) (ht : 0 < (t.1:ℝ)) (qs : 0 < (s.2:ℝ))
    (qt : 0 < (t.2:ℝ)) {k n : ℝ} (kp : 0 < k) (diff : (t.2:ℝ)=s.2+k)
    (u1 : 1 ≤ primeRoot s t) (wind : |fourth T t-fourth T s+n| ≤ tol)
    (sm : |relativeRootError s t| ≤ 1/2) (scaled : |(t.2:ℝ)/k*relativeRootError s t| ≤ 1/2) :
    |eliminatedPhase T s.1 t.1 k-n| ≤
      tol+(10/7:ℝ)*fifth T s*(512*((t.2:ℝ)+(t.2:ℝ)^2/k)*(relativeRootError s t)^2) := by
  let B := (10/7:ℝ)*fifth T s
  have bp : 0 ≤ B := by dsimp [B,fifth]; positivity
  let δ := relativeRootError s t
  let E := (t.2:ℝ)*(1+δ)^(9/2:ℝ)-s.2-k*(1+(t.2:ℝ)/k*δ)^(9/2:ℝ)
  have bound := winding_cancellation qs.le kp diff sm scaled
  have c := fourth_fifth T s qs
  have d := fourth_fifth T t qt
  have ratio := fifth_prime_ratio tp s t hs ht qs qt
  have id : eliminatedPhase T s.1 t.1 k-n = -(fourth T t-fourth T s+n)-B*E := by
    rw [eliminated_factor tp s t hs ht qs qt kp diff u1,c,d,ratio]
    dsimp only [B,E,δ]; ring
  rw [id]
  apply (abs_sub _ _).trans
  rw [abs_neg,abs_mul,abs_of_nonneg bp]
  exact add_le_add wind (mul_le_mul_of_nonneg_left bound bp)

end GaussCircle.Dual.Pair
