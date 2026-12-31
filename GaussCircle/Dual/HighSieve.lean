module

public import GaussCircle.Dual.HighBand
public import GaussCircle.Dual.ClippedSieve
public import GaussCircle.Dual.OrdinateSpacing

/-! The double large sieve for the stationary terms in [C, (4.15)].
The phase uses the exact factor 16384/25, while the spacing counts
use the smaller parameter Y = H r V. -/
@[expose] public noncomputable section
namespace GaussCircle.Dual.Pair.High
open Real Finset CommonPrime MonomialSpacing

variable {T ρ U r V z K v t : ℝ} {H q i : ℕ}

private theorem site_range (rp : 0 < r) (small : 8*10^7*r ≤ 1)
    {s : Site} (hs : s ∈ sites q i r) :
    let V := (2:ℝ)^i
    V ≤ s.1 ∧ (s.1:ℝ) < 2*V ∧ 0 < (s.2:ℝ) ∧ (s.2:ℝ) ≤ V/8 ∧
      r/100 ≤ stationaryRatio s.1 s.2 := by
  intro V
  have Vp : 0 < V := by unfold V; positivity
  obtain ⟨mem, ratio⟩ := mem_filter.mp hs
  obtain ⟨freq, shift⟩ := mem_product.mp mem
  obtain ⟨j, hj, eq⟩ := mem_image.mp freq
  obtain ⟨_, vl, vu⟩ := mem_fourierSlice.mp hj
  rw [pow_succ', eq] at vu
  rw [eq] at vl
  obtain ⟨tl, tu⟩ := mem_Icc.mp shift
  have cap : (s.2:ℝ) ≤ 10^7*r*V :=
    (Nat.cast_le.mpr tu).trans (Nat.floor_le (by positivity))
  exact ⟨by unfold V; exact_mod_cast vl, by unfold V; exact_mod_cast vu,
    Nat.cast_pos.mpr tl, by linarith only [cap, mul_le_mul_of_nonneg_right small Vp.le], ratio⟩

private theorem abscissa_bound (zp : 0 < z) (Kp : 0 < K)
    {p : Row} (hp : p ∈ rectangle z K) : |MonomialSpacing.x z K p| ≤ 10^27 := by
  obtain ⟨⟨np, _, nu⟩, ⟨kp, _, ku⟩⟩ := mem_rectangle.mp hp
  have n : 0 < (p.1:ℝ) := Int.cast_pos.mpr np
  have k : 0 < (p.2:ℝ) := Int.cast_pos.mpr kp
  unfold MonomialSpacing.x
  rw [abs_of_pos (by positivity)]
  calc
    _ ≤ (10^12:ℝ)^2 * 2^7 := by
      gcongr
      · exact (div_le_iff₀ zp).mpr nu
      · exact (div_le_iff₀ Kp).mpr ku
    _ ≤ _ := by norm_num

private theorem ordinate_bounds (rp : 0 < r) (Vp : 0 < V)
    (vl : V ≤ v) (vu : v < 2*V) (tp : 0 < t) (tu : t ≤ V/8)
    (ratio : r/100 ≤ stationaryRatio v t) :
    |legendreY r V v t| ≤ 3*100^8 ∧
      deriv (deriv (legendreD v)) t ≤ 10^22/(V*r^10) := by
  have vp := Vp.trans_le vl
  have sp := stationaryRatio_pos vp tp
  constructor
  · rw [abs_of_pos (legendreY_pos rp Vp vp tp), legendreY, legendreD_eq vp tp]
    calc
      _ ≤ r^8/V * (3*V/(r/100)^8) := by
        have : v+t ≤ 3*V := by linarith only [vu, tu, Vp]
        gcongr
      _ = _ := by field_simp
  · rw [(legendreD_second_jet vp tp).deriv]
    have one : 1 ≤ (1+stationaryRatio v t)^7 := one_le_pow₀ (by linarith only [sp])
    calc
      _ ≤ 9/(8*V*1*(r/100)^10) := by gcongr
      _ ≤ _ := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        linarith only [show 0 ≤ V*r^10 by positivity]

private theorem separate_term (R : Rectangle T ρ U H) (rp : 0 < r) (Vp : 0 < V)
    {p : Row} {s : Site} (np : 0 < (p.1:ℝ)) (kp : 0 < (p.2:ℝ))
    (vp : 0 < (s.1:ℝ)) (tp : 0 < (s.2:ℝ)) (b : ℕ → ℂ) :
    b s.1 * term T H p s =
      if (H:ℝ) / shiftAmplitude T p.2 p.1 ≤ -deriv (legendreD s.1) s.2 ∧
          -deriv (legendreD s.1) s.2 < 2*H / shiftAmplitude T p.2 p.1 then
        (√(shiftAmplitude T p.2 p.1) : ℂ) *
          (b s.1 * ↑(√(deriv (deriv (legendreD s.1)) s.2))) *
          osc (16384/25*(H*r*V)*MonomialSpacing.x (Z ρ U r) (U*r) p*legendreY r V s.1 s.2)
      else 0 := by
  simp only [term, saddle, stationaryPoint_window R.t kp np vp tp,
    stationaryPoint_weight R.t kp np vp tp, stationaryPoint_phase_normalized R rp Vp kp np vp tp,
    Complex.ofReal_mul, legendreX, MonomialSpacing.x]
  split <;> ring

private theorem amplitude_product {h : ℝ} (hp : 0 < h) (rp : 0 < r) (Vp : 0 < V) :
    √(10^30*(h*r^9))*√(10^22/(V*r^10))*√(16384/25*(h*r*V)) =
      √(10^30*10^22*(16384/25))*h := by
  rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity),
    show 10^30*(h*r^9)*(10^22/(V*r^10))*(16384/25*(h*r*V)) =
      10^30*10^22*(16384/25)*h^2 by field_simp,
    Real.sqrt_mul (by positivity), Real.sqrt_sq hp.le]

/-- The clipped double large sieve for the transformed high band, with
both spacing counts taken at tolerance 1/Y. -/
theorem main_sieve : ∃ D : ℝ, 0 < D ∧ ∀ {T ρ U r : ℝ} {H q i : ℕ},
    Rectangle T ρ U H → 0 < (H:ℝ) → 0 < r → 8*10^7*r ≤ 1 →
    1 ≤ H*r*(2:ℝ)^i → ∀ b : ℕ → ℂ, (∀ v, ‖b v‖ ≤ 1) →
    let V := (2:ℝ)^i
    let z := Z ρ U r
    let K := U*r
    let Y := H*r*V
    ‖mainSum T z K r H q i b‖ ≤ D*Real.log (2+(sites q i r).card:ℝ)*H*
      √(Bx z K 1 Y (rectangle z K))*√(By r V 1 Y (sites q i r)) := by
  let M := scalarCost (10^27) (3*100^8)
  let C := √(10^30*10^22*(16384/25))
  refine ⟨8*M*C, by unfold M C scalarCost; positivity, ?_⟩
  intro T ρ U r H q i R hp rp small large b hb V z K Y
  have Vp : 0 < V := by unfold V; positivity
  have zp : 0 < z := by have := R.u; have := R.rho; unfold z Z; positivity
  have Kp : 0 < K := mul_pos R.u rp
  let X := 16384/25*Y
  let A := √(10^30*(H*r^9))
  let B := √(10^22/(V*r^10))
  let y (s : Site) := legendreY r V s.1 s.2
  let a (p : Row) : ℂ := ↑(√(shiftAmplitude T p.2 p.1))
  let d (s : Site) : ℂ := b s.1 * ↑(√(deriv (deriv (legendreD s.1)) s.2))
  have yx : Y ≤ X := le_mul_of_one_le_left (by unfold Y; positivity) (by norm_num)
  have bounds (s : Site) (hs : s ∈ sites q i r) :
      |y s| ≤ 3*100^8 ∧ deriv (deriv (legendreD s.1)) s.2 ≤ 10^22/(V*r^10) := by
    obtain ⟨vl, vu, tp, tu, ratio⟩ := site_range rp small hs
    exact ordinate_bounds rp Vp vl vu tp tu ratio
  have ha (p : Row) (h : p ∈ rectangle z K) : ‖a p‖ ≤ A := by
    obtain ⟨⟨_, nl, nu⟩, ⟨_, kl, ku⟩⟩ := mem_rectangle.mp h
    have w : InWindow T ρ U r p.2 p.1 H :=
      ⟨R, hp, rp, by linarith only [small], nl, nu, kl, ku⟩
    unfold a
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt w.amplitude_bounds.2
  have hd (s : Site) (hs : s ∈ sites q i r) : ‖d s‖ ≤ B := by
    unfold d
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact (mul_le_of_le_one_left (Real.sqrt_nonneg _) (hb _)).trans
      (Real.sqrt_le_sqrt (bounds s hs).2)
  have est := clipped_sieve (rectangle z K) (sites q i r) (MonomialSpacing.x z K) y
    (fun p => H / shiftAmplitude T p.2 p.1) (fun p => 2*H / shiftAmplitude T p.2 p.1)
    (fun s => -deriv (legendreD s.1) s.2) a d
    (by norm_num : (0:ℝ) < 10^27) (by norm_num : (0:ℝ) < 3*100^8)
    (by unfold A; positivity : 0 < A) (by unfold B; positivity : 0 < B)
    large yx (fun _ h => abscissa_bound zp Kp h) (fun s h => (bounds s h).1) ha hd
  refine (le_of_eq ?_).trans (est.trans_eq ?_)
  · apply congrArg (fun w : ℂ => ‖w‖)
    refine sum_congr rfl fun p h => sum_congr rfl fun s hs => ?_
    obtain ⟨⟨np, _⟩, ⟨kp, _⟩⟩ := mem_rectangle.mp h
    obtain ⟨vl, _, tp, _⟩ := site_range rp small hs
    exact separate_term R rp Vp (Int.cast_pos.mpr np) (Int.cast_pos.mpr kp) (Vp.trans_le vl) tp b
  · have factor : A*B*√X = C*H := amplitude_product hp rp Vp
    rw [mul_right_comm (8*M) C, mul_assoc (8*M*_) C, ← factor]
    change 8*log (2+(sites q i r).card:ℝ) * (A*B*(M*√X*
      √(Bx z K 1 Y (rectangle z K))*√(By r V 1 Y (sites q i r)))) = _
    ring

end GaussCircle.Dual.Pair.High
