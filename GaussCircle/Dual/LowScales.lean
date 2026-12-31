module

public import GaussCircle.Dual.WangRows

/-! An alternative use of Wang's degree-five estimate below p = 0.6255.
Choose J at the sixth-derivative scale, so the sixth coordinate costs a
constant. The fifth coordinate can cross many periods. -/
set_option maxHeartbeats 1200000
@[expose] public noncomputable section
namespace GaussCircle.Dual.Low
open Real Finset

def power (p m : ℝ) := 5*p/6-m
def length (T p m : ℝ) : ℕ := ⌈T^(power p m)⌉₊ + 1
def deltaCost : ℝ := 1 + 3^6*2*100^6

variable {T p m : ℝ} {H : ℕ}

theorem bounds (ht : 1 ≤ T) (lo : 13/21 ≤ p) (mh : m ≤ 1/2) :
    2 ≤ length T p m ∧ T^(power p m) ≤ (length T p m:ℝ) ∧
      (length T p m : ℝ) ≤ 3*T^(power p m) := by
  have h := Real.one_le_rpow ht (show 0 ≤ power p m by unfold power; linarith)
  have l := Nat.le_ceil (T^(power p m))
  have n : 1 ≤ ⌈T^(power p m)⌉₊ := by exact_mod_cast h.trans l
  unfold length
  refine ⟨by omega, ?_, ?_⟩ <;> push_cast <;>
    linarith [Nat.ceil_lt_add_one (show 0 ≤ T^(power p m) by linarith)]

theorem scale (ht : 1 ≤ T) (lo : 13/21 ≤ p) (mh : m ≤ 1/2) :
    (T^(p-m))^6 ≤ T^p*(length T p m:ℝ)^6 := by
  have tp : 0 < T := by linarith
  calc
    _ = T^p*(T^(power p m))^6 := by
      rw [← Real.rpow_mul_natCast tp.le,← Real.rpow_mul_natCast tp.le,← Real.rpow_add tp]
      congr 1
      unfold power
      push_cast
      ring
    _ ≤ _ := by have := (bounds ht lo mh).2.1; gcongr

theorem variation (ht : 1 ≤ T) (lo : 13/21 ≤ p) (mh : m ≤ 1/2)
    (R : Rectangle T (T^p) (T^(p-m)) H)
    {s : ℕ × ℕ} (hs : s ∈ sites H (band (T^(p-m)))) :
    amplitude T s * ((length T p m:ℝ)/s.2)^7 ≤ 2*(100^7*3^7) := by
  apply R.variation_scale hs
  apply scaled_power ht (bounds ht lo mh).2.2 (by norm_num)
  unfold power
  push_cast
  linarith

theorem sixth (ht : 1 ≤ T) (lo : 13/21 ≤ p) (mh : m ≤ 1/2) :
    Size T (1+(length T p m:ℝ)^6 * D' T p m) deltaCost 0 := by
  have tp : 0 < T := by linarith
  have cost := scaled_power (n:=6) (p:=p) (m:=m) ht (bounds ht lo mh).2.2 (by norm_num)
    (by unfold power; push_cast; linarith)
  refine ⟨by unfold D'; positivity, by unfold deltaCost; positivity, ?_⟩
  rw [Real.rpow_zero,mul_one,deltaCost,D']
  apply add_le_add le_rfl
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right cost (by norm_num : (0:ℝ) ≤ 2))
    (by norm_num : (0:ℝ) ≤ 100^6))
  rw [div_pow, div_pow]
  exact le_of_eq (by ring)

/-- For one site, count at most H rows, 1+2D half-period labels,
and O(J) denominators for each row and label. -/
def budget (T p m L : ℝ) (H : ℕ) :=
  L * (H * (1+2*D T p m) * (10^8 * (length T p m:ℝ)))

def ratioCost : ℝ := (1*(1+2*fifthConstant)*(10^8*3))/(1/2:ℝ)

theorem ratio {L : ℝ} (ht : 1 ≤ T) (lo : 13/21 ≤ p) (mh : m ≤ 1/2)
    (hh : (H:ℝ) = T^(h p m)) (hal : T^(2*p-1)/2 ≤ L) :
    Size T (budget T p m L H / L^2) ratioCost (max 0 (d₅ p m) - p/6) := by
  have tp : 0 < T := by linarith
  have lp : 0 < L := lt_of_lt_of_le (by positivity) hal
  have h1 : Size T 1 1 0 := ⟨by norm_num,by norm_num,by simp⟩
  have hd : Size T (D T p m) fifthConstant (d₅ p m) :=
    ⟨by unfold D; positivity, by norm_num [fifthConstant], (width_eq tp p m).le⟩
  have hl := (h1.weaken ht (le_max_left 0 (d₅ p m))).add
    ((hd.apply_constant (by norm_num : (0:ℝ) < 2)).weaken ht (le_max_right 0 _))
  have hj : Size T (length T p m) 3 (power p m) :=
    ⟨by positivity, by norm_num, (bounds ht lo mh).2.2⟩
  have hH : Size T (H:ℝ) 1 (h p m) :=
    ⟨by positivity, by norm_num, by rw [one_mul,hh]⟩
  have hs := ((hH.mul hl tp).mul (hj.apply_constant (by norm_num : (0:ℝ) < 10^8)) tp)
  unfold budget
  rw [sq, mul_div_mul_left _ _ lp.ne']
  exact (hs.div_lower tp (by norm_num : (0:ℝ) < 1/2)
    (by linarith : 1/2*T^(2*p-1) ≤ L)).weaken ht (by unfold h power; linarith)

end GaussCircle.Dual.Low
