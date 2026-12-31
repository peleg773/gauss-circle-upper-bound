module

public import GaussCircle.Dual.HighSpacing

/-! An unconditional estimate for the ordinate count by spacing only the
frequencies at each fixed shift. -/

@[expose] public noncomputable section
namespace GaussCircle.Dual.Pair.High
open Real Finset

variable {r V v w t hi : ℝ}

/-- At fixed shift the denominator in the formula for D decreases, so the
increase of the numerator alone gives a lower bound for the spacing. -/
private theorem ordinate_slope (rp : 0 < r) (Vp : 0 < V) (vl : V ≤ v) (vw : v ≤ w)
    (tp : 0 < t) (tu : t ≤ hi*r*V) :
    (w-v)/(hi^8*V) ≤ legendreY r V w t - legendreY r V v t := by
  have vp := Vp.trans_le vl
  have wp := vp.trans_le vw
  have sv := stationaryRatio_pos vp tp
  have sw := stationaryRatio_pos wp tp
  have mono : stationaryRatio w t ≤ stationaryRatio v t := by
    unfold stationaryRatio
    gcongr
  have cap : stationaryRatio v t ≤ hi*r := by
    have h := Real.rpow_le_self_of_one_le (show (1:ℝ) ≤ 1+t/v from
      le_add_of_nonneg_right (by positivity)) (by norm_num : (1/8:ℝ) ≤ 1)
    have ht := (div_le_div_of_nonneg_left tp.le Vp vl).trans ((div_le_iff₀ Vp).mpr tu)
    unfold stationaryRatio
    linarith only [h, ht]
  rw [legendreY, legendreY, legendreD_eq wp tp, legendreD_eq vp tp, ← mul_sub]
  calc
    _ = r^8/V * ((w-v)/(hi*r)^8) := by rw [mul_pow]; field_simp
    _ ≤ r^8/V * ((w-v)/stationaryRatio v t^8) := by gcongr
    _ = r^8/V * ((w+t)/stationaryRatio v t^8 - (v+t)/stationaryRatio v t^8) := by
      rw [← sub_div, add_sub_add_right_eq_sub]
    _ ≤ _ := by gcongr

/-- For one first site and one second shift, all admissible second
frequencies lie in an interval of bounded length. -/
private theorem fixed_shift_count {ι : Type*} (S : Finset ι) (f : ι → ℕ) (y : ℝ)
    (rp : 0 < r) (Vp : 0 < V) (hip : 0 < hi) (tp : 0 < t) (tu : t ≤ hi*r*V)
    (data : ∀ a ∈ S, V ≤ (f a:ℝ) ∧ |y - legendreY r V (f a) t| ≤ 1/V)
    (inj : Set.InjOn f S) :
    (S.card : ℝ) ≤ 2*hi^8 + 1 := by
  have inj' : Set.InjOn (fun a => (f a:ℤ)) S :=
    fun _ ha _ hb h => inj ha hb (Int.ofNat_inj.mp h)
  rw [← card_image_of_injOn inj']
  apply VanDerCorput.card_le_of_span (by positivity)
  intro i hi' j hj ij
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hi'
  obtain ⟨b, hb, rfl⟩ := mem_image.mp hj
  rw [Int.cast_natCast, Int.cast_natCast]
  have gap := ordinate_slope rp Vp (data a ha).1 (Nat.cast_le.mpr (Int.ofNat_le.mp ij)) tp tu
  have near := add_le_add (abs_sub_le_iff.mp (data b hb).2).2 (abs_sub_le_iff.mp (data a ha).2).1
  rw [sub_add_sub_cancel] at near
  exact ((div_le_iff₀ (by positivity)).mp (gap.trans near)).trans_eq (by field_simp; ring)

/-- Fixing the first site and the second shift leaves boundedly many
choices for the second frequency, without a Robert–Sargos input. -/
theorem plain_y : ∃ C : ℝ, 0 < C ∧ ∀ {T ρ U r : ℝ} {H q i : ℕ}, Good T ρ U r H q i →
    let V := (2:ℝ)^i
    (By r V 1 (H*r*V) (sites q i r):ℝ) ≤ C*r^2*V^3 := by
  refine ⟨2*(10^7)^2*(2*(10^7)^8+1), by positivity, ?_⟩
  intro T ρ U r H q i g V
  have rp := g.rp
  have Vp : 0 < V := by unfold V; positivity
  have hr : 1 ≤ H*r := g.low.le.trans (mul_le_mul_of_nonneg_right g.vh rp.le)
  have tol : 1/(H*r*V) ≤ 1/V := one_div_le_one_div_of_le Vp (le_mul_of_one_le_left Vp.le hr)
  let J := Icc 1 ⌊10^7*r*V⌋₊
  let I := sites q i r
  let Y (s : Site) := legendreY r V s.1 s.2
  let S := (I ×ˢ I).filter fun w => |Y w.1 - Y w.2| ≤ 1/(H*r*V)
  let proj (w : Site × Site) := (w.1, w.2.2)
  have maps : Set.MapsTo proj S (I ×ˢ J : Finset _) := by
    intro w hw
    obtain ⟨h₁,h₂⟩ := mem_product.mp (mem_filter.mp hw).1
    exact mem_product.mpr ⟨h₁, (mem_product.mp (mem_filter.mp h₂).1).2⟩
  change (S.card:ℝ) ≤ _
  rw [card_eq_sum_card_fiberwise maps, Nat.cast_sum]
  refine (sum_le_sum (g := fun _ => 2*(10^7:ℝ)^8 + 1) ?_).trans ?_
  · rintro ⟨s,t⟩ hst
    obtain ⟨tl,tu⟩ := mem_Icc.mp (mem_product.mp hst).2
    apply fixed_shift_count _ (fun w => w.2.1) (Y s) rp Vp (by norm_num : (0:ℝ) < 10^7)
      (Nat.cast_pos.mpr tl) ((Nat.cast_le.mpr tu).trans (Nat.floor_le (by positivity)))
    · intro w hw
      obtain ⟨hw,eq⟩ := mem_filter.mp hw
      obtain ⟨mem,near⟩ := mem_filter.mp hw
      obtain ⟨es,et⟩ := Prod.mk.inj eq
      rw [← es, ← et]
      refine ⟨?_, near.trans tol⟩
      unfold V
      exact_mod_cast (range_site rp w.2 (mem_product.mp mem).2).1
    · intro a ha b hb e
      have eq := (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm
      obtain ⟨h₁,h₂⟩ := Prod.mk.inj eq
      exact Prod.ext h₁ (Prod.ext e h₂)
  · have freq : ((frequencies q i).card:ℝ) ≤ 2*V :=
      (Nat.cast_le.mpr card_image_le).trans (fourierSlice_card q i)
    have shift : (J.card:ℝ) ≤ 10^7*r*V := by
      unfold J
      rw [Nat.card_Icc, Nat.add_sub_cancel]
      exact Nat.floor_le (by positivity)
    have pop : (I.card:ℝ) ≤ 2*V*(10^7*r*V) := by
      apply (Nat.cast_le.mpr (card_filter_le _ _)).trans
      rw [card_product, Nat.cast_mul]
      exact mul_le_mul freq shift (by positivity) (by positivity)
    rw [sum_const, nsmul_eq_mul, card_product, Nat.cast_mul]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul pop shift (by positivity) (by positivity))
      (by positivity)).trans_eq (by ring)

end GaussCircle.Dual.Pair.High
