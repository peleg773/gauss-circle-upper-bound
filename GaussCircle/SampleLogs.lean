module

public import GaussCircle.SampleMoment
public import GaussCircle.SampleData

/-! Compare the actual W = H/R and Y = HN/R² with (48).
The estimates hold simultaneously for all rounding choices. -/
set_option maxHeartbeats 1200000
@[expose] public noncomputable section
namespace GaussCircle.Sampling
open Real Filter

variable {T p m u c k N R K L d : ℝ}

theorem logs_eventually (c : ℝ) (hd : 0 < d) :
    ∃ T₀ : ℝ, 1 ≤ T₀ ∧ ∀ T : ℝ, T₀ ≤ T → c ≤ T^d ∧ log T ≤ T^d := by
  have h : ∀ᶠ T : ℝ in atTop, c ≤ T^d ∧ log T ≤ T^d := by
    filter_upwards [tendsto_rpow_atTop hd (eventually_ge_atTop c),
      (isLittleO_log_rpow_atTop hd).bound (by norm_num : (0:ℝ) < 1),eventually_ge_atTop 1]
      with T hc hl ht
    exact ⟨hc,by simpa only [Real.norm_eq_abs,one_mul,abs_of_nonneg (Real.log_nonneg ht),
      abs_of_nonneg (Real.rpow_nonneg (zero_le_one.trans ht) d)] using hl⟩
  obtain ⟨M,hM⟩ := eventually_atTop.mp h
  exact ⟨max 1 M,le_max_left ..,fun T hT => hM T ((le_max_right ..).trans hT)⟩

theorem log_scales (ht : 4 ≤ T) (hc : 2 ≤ c) (hd : 0 < d) (hc' : c ≤ T^d)
    (hl : log T ≤ T^d) (s : Scales T p m u c k N R K L) :
    let a := logb T (T^(h p m)/R)
    let b := logb T (T^(h p m)*N/R^2)
    w p u-2*d ≤ a ∧ a ≤ w p u+2*d ∧ y p u-5*d ≤ b ∧ b ≤ y p u+5*d := by
  intro a b
  have tp : 0 < T := by linarith
  have hb : 1 < T := by linarith
  have cp : 0 < c := by linarith
  have cn := (logb_le_iff_le_rpow hb cp).mpr hc'
  have hret := Scales.retreat_ge ht u
  have rp := zero_lt_one.trans_le hret
  have lr : 0 ≤ logb T (retreat T u) := logb_nonneg hb hret
  have ur : logb T (retreat T u) ≤ d := (logb_le_iff_le_rpow hb rp).mpr (by
    unfold retreat
    split
    · linarith
    · exact hl)
  have cmp {x y : ℝ} (xp : 0 < x) (yp : 0 < y) (h : comparable c x y) :
      logb T y-d ≤ logb T x ∧ logb T x ≤ logb T y+d := by
    have lo := logb_le_logb_of_le hb (div_pos yp cp) h.1
    have hi := logb_le_logb_of_le hb xp h.2
    rw [logb_div yp.ne' cp.ne'] at lo
    rw [logb_mul cp.ne' yp.ne'] at hi
    constructor <;> linarith
  have nn := s.n_pos
  have rr := s.r_pos
  have hn := cmp nn (by positivity) s.dissection
  have hr := cmp rr (by positivity) s.modulus
  rw [logb_div (by positivity) rp.ne',logb_rpow tp hb.ne'] at hn
  rw [logb_mul (by positivity) (by positivity),logb_rpow tp hb.ne',Real.sqrt_eq_rpow,
    logb_rpow_eq_mul_logb_of_pos rp] at hr
  unfold a b
  rw [logb_div (by positivity) rr.ne',logb_div (by positivity) (by positivity),
    logb_mul (by positivity) nn.ne',logb_rpow tp hb.ne',← Real.rpow_two,
    logb_rpow_eq_mul_logb_of_pos rr]
  unfold rExp n at hr
  unfold n at hn
  unfold w y h
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem valid_range {a b : ℝ} (ht : 1 < T) (hr : SampleRegion p m)
    (he : u ≤ edge p) (hu : 0 ≤ u) (hu' : p+u ≤ 5/7)
    (hd : d ≤ 1/1000000)
    (h₁ : w p u-2*d ≤ a) (h₂ : a ≤ w p u+2*d)
    (h₃ : y p u-5*d ≤ b) (h₄ : b ≤ y p u+5*d) :
    d ≤ a ∧ a ≤ 1 ∧ b ≤ 10*a ∧ (select p).valid (T^a) (T^b) := by
  have tp := zero_lt_one.trans ht
  obtain ⟨lo,hi,_⟩ := hr
  unfold w at h₁ h₂
  unfold y at h₃ h₄
  unfold edge at he
  have ha : 0 < a := by linarith
  refine ⟨by linarith,by linarith,by linarith,?_⟩
  unfold select
  split
  · rw [Order.valid,← Real.rpow_mul_natCast tp.le]
    apply Real.rpow_le_rpow_of_exponent_le ht.le
    push_cast
    linarith
  split
  · rw [Order.valid,← Real.rpow_mul tp.le,← Real.rpow_mul tp.le]
    constructor <;> apply Real.rpow_le_rpow_of_exponent_le ht.le <;> linarith
  · rw [Order.valid,log_ratio ht]
    have h : 0 < 6*a := by positivity
    exact ⟨(le_div_iff₀ h).mpr (by linarith),(div_le_iff₀ h).mpr (by linarith)⟩

end GaussCircle.Sampling
