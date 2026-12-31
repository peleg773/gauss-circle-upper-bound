module

public import GaussCircle.Dual.HighScales
public import GaussCircle.Dual.HighReturn

/-! The stationary cutoff in [C, (4.15)]. The positive frequencies in
the actual half-open window lie in the finite set used for the sieve. -/
set_option maxHeartbeats 1400000
@[expose] public noncomputable section
namespace GaussCircle.Dual.Pair.High
open Real Finset CommonPrime MonomialSpacing

variable {T ρ U r : ℝ} {H q i v t : ℕ} {p : Row}

private theorem eighth_inc {s : ℝ} (sp : 0 < s) (su : s ≤ 1) :
    (1+s)^8 ≤ 1+255*s := by
  have inc (n : ℕ) : (1+s)^n ≤ 1+((2:ℝ)^n-1)*s := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ,pow_succ]
      apply (mul_le_mul_of_nonneg_right ih (by positivity : 0 ≤ 1+s)).trans
      have m : 0 ≤ (2:ℝ)^n-1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
      nlinarith only [mul_nonneg m (mul_nonneg sp.le (sub_nonneg.mpr su))]
  have h := inc 8
  norm_num at h
  exact h

theorem Good.support (g : Good T ρ U r H q i)
    (hp : p ∈ rectangle (Z ρ U r) (U*r)) (hv : v ∈ frequencies q i)
    (ht : 0 < t) (l : (H:ℝ) ≤ saddle T p (v,t)) (u : saddle T p (v,t) < 2*H) :
    t ∈ shifts r ((2:ℝ)^i) v := by
  obtain ⟨a,b⟩ := range_frequency hv
  have vp : 0 < (v:ℝ) := Nat.cast_pos.mpr ((pow_pos (by decide) i).trans_le a)
  have tp : 0 < (t:ℝ) := Nat.cast_pos.mpr ht
  have rp := g.rp
  have np : 0 < (p.1:ℝ) := Int.cast_pos.mpr (mem_rectangle.mp hp).1.1
  have kp : 0 < (p.2:ℝ) := Int.cast_pos.mpr (mem_rectangle.mp hp).2.1
  obtain ⟨sl,su⟩ := (g.window hp).ratio_bounds l u.le
  unfold saddle at sl su
  rw [stationaryPoint_ratio g.t kp np vp tp] at sl su
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨ht,Nat.le_floor ?_⟩,sl⟩
  have ss := eighth_inc (stationaryRatio_pos vp tp)
    (su.trans (by linarith only [g.small]))
  have vs : (v:ℝ) ≤ 2*(2:ℝ)^i := by exact_mod_cast b.le
  have s₁ := mul_le_mul_of_nonneg_left ss vp.le
  rw [stationaryRatio_pow vp tp] at s₁
  linarith only [s₁, mul_le_mul_of_nonneg_left su vp.le, mul_le_mul_of_nonneg_right vs rp.le,
    show 0 ≤ r*(2:ℝ)^i by positivity]

/-- A single row of the positive-frequency transformation. It involves
no cancellation in n, k or v. The error has the scale on p. 14 of [C]. -/
def RowTransform : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ {T ρ U r : ℝ} {H q i : ℕ}, Good T ρ U r H q i →
    ∀ p ∈ rectangle (Z ρ U r) (U*r), ∀ v ∈ frequencies q i,
      let V := (2:ℝ)^i
      ‖original T H p v - osc (-1/8) * (∑ t ∈ Icc 1 v, term T H p (v,t))‖ ≤
        C*(H/√(H*r*V)+log (2+r*V))

theorem Good.window_sum (g : Good T ρ U r H q i)
    (hp : p ∈ rectangle (Z ρ U r) (U*r)) (hv : v ∈ frequencies q i) :
    (∑ t ∈ shifts r ((2:ℝ)^i) v, term T H p (v,t)) =
    ∑ t ∈ Icc 1 v, term T H p (v,t) := by
  have sub : shifts r ((2:ℝ)^i) v ⊆ Icc 1 v := by
    intro t ht
    obtain ⟨a,b⟩ := mem_Icc.mp (mem_filter.mp ht).1
    refine mem_Icc.mpr ⟨a,b.trans ?_⟩
    have rp := g.rp
    have l : (2:ℝ)^i ≤ v := by exact_mod_cast (range_frequency hv).1
    apply Nat.cast_le (α:=ℝ) |>.mp
    exact (Nat.floor_le (by positivity)).trans
      ((mul_le_of_le_one_left (by positivity) (by linarith only [g.small])).trans l)
  apply sum_subset sub
  intro t ht hn
  unfold term
  dsimp only
  exact ite_eq_right (fun h => hn (g.support hp hv (mem_Icc.mp ht).1 h.1 h.2))

end GaussCircle.Dual.Pair.High
