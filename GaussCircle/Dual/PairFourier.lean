/-
Adapted from Marcin Bartosiak's gauss-circle-23-74 (Apache-2.0).
Modified imports, namespaces and statements. See PairProvenance.md.
-/
module

public import GaussCircle.CubicCounting
public import GaussCircle.Recovery.SawFejer
public import GaussCircle.Recovery.SawSpectrum

/-! The Fourier majorant of [C, (4.12)] and the summation of
the bands from (4.17). Indices j represent frequencies j+1. -/
set_option maxHeartbeats 1000000
@[expose] public noncomputable section
namespace GaussCircle.Dual.Pair
open CommonPrime ShortShift.Revision04.SawSpectrum ShortShift.Revision04.Fejer Finset Real

theorem near_window (u e : ℝ) (ep : 0 ≤ e) {Q : ℕ} (big : 2 ≤ Q) (guard : 8*(Q:ℝ)*e ≤ 1) :
    ((Cubic.near u e).card:ℝ) ≤ (4/(Q:ℝ))*fejerKernel Q u := by
  have q2 : (2:ℝ) ≤ Q := by exact_mod_cast big
  have qp : (0:ℝ) < Q := by linarith only [q2]
  have et : e ≤ 1/8 := by nlinarith only [guard,mul_le_mul_of_nonneg_right q2 ep,ep]
  by_cases ne : (Cubic.near u e).Nonempty
  · obtain ⟨w,hw⟩ := ne
    obtain ⟨left,right⟩ := Cubic.mem_integers.mp hw
    have rnd : round u=w := round_eq_iff.mpr ⟨by linarith only [right,et],by linarith only [left,et]⟩
    have dist : integerDistance u ≤ e := by
      change |u-(round u:ℝ)| ≤ e
      rw [rnd,abs_le]; constructor <;> linarith only [left,right]
    have kernel := fejer_near (u:=u) (by omega : 0 < Q)
      ((mul_le_mul_of_nonneg_left dist (by positivity : 0 ≤ 8*(Q:ℝ))).trans guard)
    have card := Cubic.count_near u ep
    have lt : ((Cubic.near u e).card:ℝ) < 2 := by linarith only [card,et]
    have two : (Cubic.near u e).card < 2 := by exact_mod_cast lt
    have one : (Cubic.near u e).card ≤ 1 := by omega
    apply (show ((Cubic.near u e).card:ℝ) ≤ 1 by exact_mod_cast one).trans
    calc 1 = (4/(Q:ℝ))*((Q:ℝ)/4) := by field_simp
         _ ≤ _ := mul_le_mul_of_nonneg_left kernel (by positivity)
  · rw [not_nonempty_iff_eq_empty.mp ne,card_empty,Nat.cast_zero]
    exact mul_nonneg (by positivity) (fejer_nonneg ..)

/-- Sum the positive Fejer kernel across every site before taking the
    absolute value of a Fourier column. The last coefficient is zero,
    so the last surviving integer frequency is Q-1. -/
theorem fejer_columns {ι : Type*} (I : Finset ι) (f : ι → ℝ) {Q : ℕ} (hp : 0 < Q) :
    ∑ a ∈ I,fejerKernel Q (f a) ≤ (I.card:ℝ)+
      2*∑ j ∈ range (Q-1), ‖∑ a ∈ I,osc (((j+1:ℕ):ℝ)*f a)‖ := by
  classical
  let w := fun j : ℕ ↦ fejerFactor Q (j+1:ℕ)
  let z := fun (a : ι) (j : ℕ) ↦ osc (((j+1:ℕ):ℝ)*f a)
  have split (g : ℕ → ℝ) : ∑ j ∈ range Q,g j=(∑ j ∈ range (Q-1),g j)+g (Q-1) := by
    conv_lhs => rw [show Q=Q-1+1 by omega,sum_range_succ]
  have zero : w (Q-1)=0 := by
    dsimp only [w,fejerFactor]; rw [show Q-1+1=Q by omega]; simp
  have row (a : ι) : fejerKernel Q (f a)=1+2*∑ j ∈ range (Q-1),w j*(z a j).re := by
    rw [fejer_cosines Q hp]
    simp only [Complex.re_sum,Complex.smul_re,smul_eq_mul]
    change 1+2*∑ j ∈ range Q,w j*(z a j).re=_
    rw [split,zero,zero_mul,add_zero]
  calc _ = (I.card:ℝ)+2*∑ a ∈ I,∑ j ∈ range (Q-1),w j*(z a j).re := by
             simp only [row,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,mul_one]
       _ = (I.card:ℝ)+2*∑ j ∈ range (Q-1),w j*(∑ a ∈ I,z a j).re := by
             rw [sum_comm]; simp only [Complex.re_sum,mul_sum]
       _ ≤ _ := by
             gcongr with j
             obtain ⟨wp,wu⟩ := fejerFactor_bounds Q (j+1:ℕ)
             exact (mul_le_mul_of_nonneg_left (Complex.re_le_norm _) wp).trans
               (mul_le_of_le_one_left (norm_nonneg _) wu)

/-- Normalize the Fejer majorant without dropping either power of the
    integer cutoff. The constant may depend on the fixed choice of c. -/
theorem fejer_column_price {B F Z K H r v c A M S : ℝ} (bp : 0 ≤ B) (fp : 1 ≤ F)
    (zp : 0 < Z) (kp : 0 < K) (hp : 0 < H) (rp : 0 < r) (vp : 0 < v) (cp : 0 < c)
    (mp : 0 ≤ M) (size : A ≤ F*Z*K*H) (eq : S*r=Z*K*v/r)
    {Q : ℕ} (choice : Q=⌊c*(S*r)⌋₊) (big : 2 ≤ Q) :
    B*(v/(H*r))*(4/(Q:ℝ))*(A+2*M) ≤ (16*B*F/c)*(1+M/(Z*K*H)) := by
  have q2 : (2:ℝ) ≤ Q := by exact_mod_cast big
  have qp : (0:ℝ) < Q := by linarith only [q2]
  have ceil := Nat.lt_floor_add_one (c*(S*r))
  rw [← choice] at ceil
  have room : Z*K*v/r ≤ 2*(Q:ℝ)/c := (le_div_iff₀ cp).mpr (by
    rw [eq] at ceil
    linarith only [ceil,q2])
  have scale : (Z*K*v/r)*c/(Q:ℝ) ≤ 2 := (div_le_iff₀ qp).mpr ((le_div_iff₀ cp).mp room)
  let a := B*(v/(H*r))*(4/(Q:ℝ))
  have an : 0 ≤ a := by dsimp [a]; positivity
  have main : a*(F*Z*K*H) ≤ 16*B*F/c := by
    calc _ = ((Z*K*v/r)*c/(Q:ℝ))*(4*B*F/c) := by dsimp [a]; field_simp
         _ ≤ 2*(4*B*F/c) := mul_le_mul_of_nonneg_right scale (by positivity)
         _ ≤ _ := by
           calc 2*(4*B*F/c) = 8*(B*F/c) := by ring
                _ ≤ 16*(B*F/c) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
                _ = _ := by ring
  have remain : a*(2*M) ≤ (16*B*F/c)*(M/(Z*K*H)) := by
    calc _ = ((Z*K*v/r)*c/(Q:ℝ))*(8*B/c)*(M/(Z*K*H)) := by dsimp [a]; field_simp; ring
         _ ≤ (2*(8*B/c))*(M/(Z*K*H)) :=
           mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right scale (by positivity)) (by positivity)
         _ ≤ _ := by
           apply mul_le_mul_of_nonneg_right _ (by positivity)
           calc 2*(8*B/c)=16*B/c := by ring
                _ ≤ _ := div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity) fp) cp.le
  change a*(A+2*M) ≤ _
  rw [mul_add,mul_add,mul_one]
  exact add_le_add ((mul_le_mul_of_nonneg_left size an).trans main) remain

def fourierSlice (Q i : ℕ) := (range (Q-1)).filter (fun j ↦ Nat.log 2 (j+1)=i)

theorem mem_fourierSlice {Q i j : ℕ} : j ∈ fourierSlice Q i ↔
    j+1 < Q ∧ 2^i ≤ j+1 ∧ j+1 < 2^(i+1) := by
  simp only [fourierSlice,mem_filter,mem_range,Nat.log_eq_iff (b:=2) (m:=i) (Or.inr ⟨by decide, Nat.succ_ne_zero j⟩)]
  omega

theorem sum_dyadic_powers (n : ℕ) :
    (∑ i ∈ range (n+1), (2:ℝ)^i) ≤ 2*2^n ∧
      (∑ i ∈ range (n+1), √((2:ℝ)^i)) ≤ 4*√((2:ℝ)^n) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    obtain ⟨one,two⟩ := ih
    have root : (4:ℝ) ≤ 3*√2 := by nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ)≤2),Real.sqrt_nonneg 2]
    have price := mul_le_mul_of_nonneg_right root (Real.sqrt_nonneg ((2:ℝ)^n))
    rw [sum_range_succ,sum_range_succ (f:=fun i ↦ √((2:ℝ)^i)),pow_succ,Real.sqrt_mul (by positivity)]
    constructor <;> nlinarith only [one,two,price]

/-- Sum a (4.17) estimate on the actual truncated dyadic Fourier bands.
    P and L are the coefficients of V and sqrt(V). The term g allows
    a separate estimate on the short bands. -/
theorem aggregate_columns {Q : ℕ} (big : 2 ≤ Q) (f g : ℕ → ℝ) {P L : ℝ} (pp : 0 ≤ P) (lp : 0 ≤ L)
    (band : ∀ i : ℕ, 2^i < Q →
        (∑ j ∈ fourierSlice Q i, f j) ≤ P*(2:ℝ)^i+L*√((2:ℝ)^i)+g i) :
    (∑ j ∈ range (Q-1), f j) ≤ 2*P*(Q:ℝ)+4*L*√(Q:ℝ) + ∑ i ∈ range (Nat.log 2 (Q-1)+1), g i := by
  classical
  let e := Nat.log 2 (Q-1)
  let I := range (e+1)
  have maps (j : ℕ) (hj : j ∈ range (Q-1)) : Nat.log 2 (j+1) ∈ I := by
    have bound := mem_range.mp hj
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (by omega : j+1 ≤ Q-1)))
  have split := sum_fiberwise_of_maps_to (s:=range (Q-1)) (t:=I) maps f
  have up : 2^e ≤ Q-1 := Nat.pow_log_le_self _ (by omega)
  have top : (2:ℝ)^e ≤ (Q:ℝ) := by exact_mod_cast (show 2^e ≤ Q by omega)
  obtain ⟨s₁,s₂⟩ := sum_dyadic_powers e
  calc _ = ∑ i ∈ I,∑ j ∈ fourierSlice Q i, f j := split.symm
       _ ≤ ∑ i ∈ I,(P*(2:ℝ)^i+L*√((2:ℝ)^i)+g i) := by
         apply sum_le_sum; intro i hi
         have le : i ≤ e := Nat.le_of_lt_succ (mem_range.mp hi)
         exact band i ((Nat.pow_le_pow_right (by decide : 0<2) le).trans_lt (by omega : 2^e<Q))
       _ = P*(∑ i ∈ I,(2:ℝ)^i)+L*(∑ i ∈ I,√((2:ℝ)^i)) + ∑ i ∈ I, g i := by
         rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum]
       _ ≤ P*(2*(Q:ℝ))+L*(4*√(Q:ℝ)) + ∑ i ∈ I, g i := by
         apply add_le_add_left
         exact add_le_add (mul_le_mul_of_nonneg_left (s₁.trans (by linarith only [top])) pp)
           (mul_le_mul_of_nonneg_left (s₂.trans (by linarith only [Real.sqrt_le_sqrt top])) lp)
       _ = _ := by unfold I e; ring

end GaussCircle.Dual.Pair
