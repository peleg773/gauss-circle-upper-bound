module

public import GaussCircle.Dual.PairCover

/-! Equations (4.10)–(4.12) of [C] for the actual rounded length,
with the geometric losses included in the Fourier cutoff. -/
set_option maxHeartbeats 1400000
@[expose] public noncomputable section
namespace GaussCircle.Dual.Pair
open Real Finset

open CommonPrime

def cut : ℝ := 1/(8*shiftConst)
def cost : ℝ := 16*4000000*(2*10^12)/cut

theorem cut_pos : 0 < cut := by unfold cut shiftConst; positivity
theorem cost_pos : 0 < cost := by unfold cost; have := cut_pos; positivity

def column (T z K : ℝ) (H j : ℕ) :=
  ‖∑ a ∈ windowBox z K H, osc (((j+1:ℕ):ℝ)*predicted T a)‖

variable {T ρ U r : ℝ} {H J : ℕ}

theorem dyad_columns (R : Rectangle T ρ U H) (S : Scales T ρ U J H)
    (rp : 0 < r) (ru : r ≤ (2000*2^6)*width ρ U J 6)
    (sm : width ρ U J 5/r ≤ thinRatio)
    (q : ℕ) (hq : q = Q cut ρ U (width ρ U J 5) r) (big : 2 ≤ q)
    (guard : (q:ℝ)*(H*width ρ U J 5^2/r) ≤ cut) :
    let z := Z ρ U r
    let K := U*r
    ((dyad J H T U 0 r).card:ℝ) / (H*U) ≤ cost *
      (1+(∑ j ∈ range (q-1),column T z K H j)/(z*K*H)) := by
  intro z K
  let v := width ρ U J 5
  let d := shiftConst * ((H:ℝ)*v^2/r)
  let I := windowBox z K H
  have up := R.u
  have hp := S.hp
  have hr := R.rho
  have hj := zero_lt_one.trans_le S.jp
  have vp : 0 < v := by unfold v width; positivity
  have zp : 0 < z := by unfold z Z; positivity
  have kp : 0 < K := mul_pos up rp
  have dp : 0 ≤ d := by unfold d shiftConst; positivity
  have g : 8*(q:ℝ)*d ≤ 1 := by
    have pos : 0 < 8 * shiftConst := by unfold shiftConst; positivity
    apply le_trans _ ((le_div_iff₀ pos).mp guard)
    unfold d v
    exact le_of_eq (by ring)
  have hw (a : Triple) :
      ((shifts T v r H a).card:ℝ) ≤ (4/(q:ℝ))*fejerKernel q (predicted T a) :=
    near_window _ d dp big g
  have h := sum_le_sum (s := I) (fun a _ => hw a)
  rw [← mul_sum] at h
  have h' := h.trans (mul_le_mul_of_nonneg_left
    (fejer_columns I (predicted T) (by omega : 0 < q)) (by positivity))
  have eq : (ρ*v/U^3)*r = z*K*v/r := by unfold z Z K; field_simp
  have choice : q = ⌊cut * (ρ*v/U^3*r)⌋₊ := by
    rw [hq,Q,scale]
    unfold v
    congr 2
    ring
  have hn : 0 ≤ ∑ j ∈ range (q-1), column T z K H j :=
    sum_nonneg fun _ _ => norm_nonneg _
  apply (dyad_rectangle R S rp ru sm).trans
  apply (mul_le_mul_of_nonneg_left h' (by positivity : 0 ≤ 4000000 * (v/(H*r)))).trans
  rw [← mul_assoc]
  exact fejer_column_price (by norm_num : (0:ℝ) ≤ 4000000) (by norm_num)
    zp kp hp rp vp cut_pos hn (windowBox_card zp kp H) eq choice big

end GaussCircle.Dual.Pair
