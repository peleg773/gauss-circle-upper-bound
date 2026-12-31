module

public import GaussCircle.Dual.HighNormal
public import GaussCircle.Dual.HighOuter

/-! The stationary point of an interior mode belongs strictly to the
physical interval. Both endpoints have bounded normalized coordinates. -/
set_option maxHeartbeats 1400000
@[expose] public noncomputable section
namespace GaussCircle.Dual.Pair.High
open Real Finset MonomialSpacing

structure Interior (T : ℝ) (H : ℕ) (p : Row) (v : ℕ) (n : ℤ) (X s a b : ℝ) : Prop
    extends Center T p v n X s where
  np : 0 < n
  low : (H:ℝ) < X
  high : X < 2*H
  window : interiorMode T H p v n
  su : s ≤ 1
  left : X*a^9 = H
  right : X*b^9 = 2*H
  ha : 1/2 ≤ a
  al : a < 1
  bl : 1 < b
  hb : b ≤ 2
  bound : rowSlope T p v H - n ≤ 10^9*((v:ℝ)*s)
  point : saddle T p (v,n.toNat) = X

private theorem endpoints {H X : ℝ} (hp : 0 < H) (l : H < X) (u : X < 2*H) :
    ∃ a b : ℝ, X*a^9 = H ∧ X*b^9 = 2*H ∧ 1/2 ≤ a ∧ a < 1 ∧ 1 < b ∧ b ≤ 2 := by
  have xp := hp.trans l
  have h {y : ℝ} (yp : 0 < y) : X*((y/X)^(1/9:ℝ))^9 = y := by
    rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ y/X)]
    norm_num
    field_simp
  have a := h hp
  have b := h (show 0 < 2*H by positivity)
  refine ⟨_,_,a,b,?_,rpow_lt_one (by positivity) ((div_lt_one xp).mpr l) (by norm_num),
    one_lt_rpow ((one_lt_div xp).mpr u) (by norm_num),?_⟩
  · apply le_of_pow_le_pow_left₀ (by decide : (9:ℕ) ≠ 0) (by positivity)
    apply le_of_mul_le_mul_left _ xp
    rw [a]
    linarith
  · apply le_of_pow_le_pow_left₀ (by decide : (9:ℕ) ≠ 0) (by positivity)
    apply le_of_mul_le_mul_left _ xp
    rw [b]
    linarith

theorem Good.interior {T ρ U r : ℝ} {H q i v : ℕ} {p : Row} (g : Good T ρ U r H q i)
    (hp : p ∈ rectangle (Z ρ U r) (U*r)) (hv : v ∈ frequencies q i)
    {n : ℤ} (h : interiorMode T H p v n) :
    ∃ X s a b : ℝ, Interior T H p v n X s a b := by
  have hh : (H:ℝ) ≤ 2*H := by linarith only [g.hp]
  have m : 0 ≤ rowSlope T p v (2*H) := (g.slope hp hv hh).1
  have np : 0 < n := Int.cast_pos (R:=ℝ) |>.mp (by linarith only [m,h.2])
  have vp : 0 < (v:ℝ) := Nat.cast_pos.mpr ((pow_pos (by decide) i).trans_le (range_frequency hv).1)
  have c : ContinuousOn (rowSlope T p v) (Set.Icc (H:ℝ) (2*H)) := fun _ hx =>
    (slope_jet T p v (g.hp.trans_le hx.1)).continuousAt.continuousWithinAt
  obtain ⟨X,hX,eq⟩ := intermediate_value_Icc' hh c
    (show (n:ℝ) ∈ Set.Icc (rowSlope T p v (2*H)) (rowSlope T p v H) from
      ⟨by linarith only [h.2],by linarith only [h.1]⟩)
  have low : (H:ℝ) < X := hX.1.lt_of_ne (fun e => by rw [← e] at eq; linarith only [h.1,eq])
  have high : X < 2*H := hX.2.lt_of_ne (fun e => by rw [e] at eq; linarith only [h.2,eq])
  obtain ⟨a,b,la,lb,ha,al,bl,hb⟩ := endpoints g.hp low high
  let s := shiftRoot T p.2 p.1/X^(1/9:ℝ)
  obtain ⟨sl,su⟩ := (g.window hp).ratio_bounds hX.1 hX.2
  have sp : 0 < s := lt_of_lt_of_le (div_pos g.rp (by norm_num)) sl
  have xp := g.hp.trans low
  refine ⟨X,s,a,b,⟨⟨xp,sp,vp,rfl,?_⟩,np,low,high,h,?_,la,lb,ha,al,bl,hb,?_,?_⟩⟩
  · unfold rowSlope harmonicSlope at eq
    unfold s
    linarith only [eq]
  · unfold s
    linarith only [su,g.small]
  · have vl : (2:ℝ)^i ≤ v := by exact_mod_cast (range_frequency hv).1
    have h₁ := mul_le_mul vl sl (div_pos g.rp (by norm_num)).le vp.le
    have h₂ : rowSlope T p v H ≤ 10^7*r*(2:ℝ)^i := (g.slope hp hv le_rfl).2
    unfold s
    linarith only [h₁,h₂, Int.cast_pos (R:=ℝ) |>.mpr np]
  · have kp := Int.cast_pos (R:=ℝ) |>.mpr (mem_rectangle.mp hp).2.1
    have np' := Int.cast_pos (R:=ℝ) |>.mpr (mem_rectangle.mp hp).1.1
    have tp : 0 < (n.toNat:ℝ) := Nat.cast_pos.mpr (by omega)
    exact ((stationaryPoint_iff g.t kp np' vp tp xp).mp
      (eq.trans (by exact_mod_cast (Int.toNat_of_nonneg np.le).symm))).symm

end GaussCircle.Dual.Pair.High
