module

public import GaussCircle.Dual.HighBand

/-! Actual scales on the Fourier bands requiring a transformation.
All frequency and displacement cutoffs are retained. -/
set_option maxHeartbeats 1200000
@[expose] public noncomputable section
namespace GaussCircle.Dual.Pair.High
open Real Finset MonomialSpacing

variable {T ρ U r : ℝ} {H q i v t : ℕ}

structure Good (T ρ U r : ℝ) (H q i : ℕ) : Prop extends Rectangle T ρ U H where
  ht : 4 ≤ T
  hp : 0 < (H:ℝ)
  hu : (H:ℝ) ≤ U
  ut : U ≤ T
  rt : ρ ≤ T
  rp : 0 < r
  small : 8*10^7*r ≤ 1
  low : 1 < (2:ℝ)^i*r
  high : (H:ℝ) < ((2:ℝ)^i)^3*r
  vq : 2^i < q
  qh : (q:ℝ) ≤ H*r

theorem range_frequency (hv : v ∈ frequencies q i) : 2^i ≤ v ∧ v < 2*2^i := by
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
  simpa only [pow_succ'] using (mem_fourierSlice.mp hj).2

theorem range_site (rp : 0 < r) (p : Site) (h : p ∈ sites q i r) :
    (2:ℕ)^i ≤ p.1 ∧ p.1 < 2*2^i ∧
      (1/100:ℝ)*r*((2:ℕ)^i:ℕ) ≤ (p.2:ℝ) ∧ (p.2:ℝ) ≤ 10^7*r*((2:ℕ)^i:ℕ) := by
  obtain ⟨h,h'⟩ := mem_filter.mp h
  obtain ⟨hv,ht⟩ := mem_product.mp h
  obtain ⟨vl,vu⟩ := range_frequency hv
  obtain ⟨tl,tu⟩ := mem_Icc.mp ht
  have tp : 0 < (p.2:ℝ) := Nat.cast_pos.mpr tl
  have vp : 0 < (p.1:ℝ) := Nat.cast_pos.mpr ((pow_pos (by decide) i).trans_le vl)
  have sm : stationaryRatio p.1 p.2 ≤ (p.2:ℝ)/p.1 := by
    have h := Real.rpow_le_self_of_one_le (show (1:ℝ) ≤ 1+(p.2:ℝ)/p.1 by
      exact le_add_of_nonneg_right (by positivity)) (show (1/8:ℝ) ≤ 1 by norm_num)
    unfold stationaryRatio
    linarith
  refine ⟨vl,vu,?_,?_⟩
  · apply (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr vl) (by positivity : 0 ≤ 1/100*r)).trans
    linarith only [(le_div_iff₀ vp).mp (h'.trans sm)]
  · push_cast
    exact (Nat.cast_le.mpr tu).trans (Nat.floor_le (by positivity))

namespace Good
variable (g : Good T ρ U r H q i)
include g

theorem h1 : 1 ≤ (H:ℝ) := by exact_mod_cast (show 1 ≤ H from Nat.cast_pos.mp g.hp)
theorem r1 : r ≤ 1 := by linarith only [g.small]
theorem vh : (2:ℝ)^i ≤ H :=
  (show (2:ℝ)^i ≤ q by exact_mod_cast g.vq.le).trans (g.qh.trans
    (mul_le_of_le_one_right g.hp.le g.r1))
theorem vt : (2:ℝ)^i ≤ T := g.vh.trans (g.hu.trans g.ut)
theorem yp : 1 ≤ H*r*(2:ℝ)^i := by
  rw [mul_assoc,mul_comm r]
  exact one_le_mul_of_one_le_of_one_le g.h1 g.low.le
theorem zp : 0 < Z ρ U r := by
  have := g.rp
  have := g.u
  have := g.rho
  unfold Z
  positivity
theorem kp : 0 < U*r := mul_pos g.u g.rp

theorem window {p : Row} (hp : p ∈ rectangle (Z ρ U r) (U*r)) :
    InWindow T ρ U r p.2 p.1 H := by
  obtain ⟨⟨_,nl,nu⟩,⟨_,kl,ku⟩⟩ := mem_rectangle.mp hp
  exact ⟨g.toRectangle,g.hp,g.rp,by linarith only [g.r1],nl,nu,kl,ku⟩

theorem site_population : ((sites q i r).card:ℝ) ≤ 2*T^2 := by
  have freq : ((frequencies q i).card:ℝ) ≤ 2*T :=
    (Nat.cast_le.mpr card_image_le).trans ((fourierSlice_card q i).trans
      (mul_le_mul_of_nonneg_left g.vt (by norm_num)))
  have shift : ((Icc 1 ⌊10^7*r*(2:ℝ)^i⌋₊).card:ℝ) ≤ T := by
    rw [Nat.card_Icc,Nat.add_sub_cancel]
    have rp := g.rp
    apply (Nat.floor_le (by positivity)).trans
    exact (mul_le_of_le_one_left (by positivity) (by linarith only [g.small])).trans g.vt
  unfold sites
  dsimp only
  apply (Nat.cast_le.mpr (card_filter_le _ _)).trans
  rw [card_product,Nat.cast_mul]
  have tp := g.t
  exact (mul_le_mul freq shift (by positivity) (by positivity)).trans_eq (by ring)

end Good
end GaussCircle.Dual.Pair.High
