module

public import GaussCircle.ArcRowBound

/-! Sharp Poisson summation for a dyadic row in Lemma 7. The
closed interval of dual slopes includes endpoint saddles. -/
set_option maxHeartbeats 1500000
@[expose] public noncomputable section
namespace GaussCircle.Arc.Third
open Real Finset Dual.Pair.High VanDerCorput

def dual (ℓ α u v ω a b : ℝ) :=
  ∑ q ∈ Icc ⌈slope ℓ u v ω b⌉ ⌊slope ℓ u v ω a⌋, response ℓ α u v ω q

def errorBound (B ℓ u a : ℝ) :=
  (65 + 200*price B (size ℓ u a)) * (width ℓ u a + log (2+extent ℓ u a))

namespace Data
variable {ℓ u v ω a b B : ℝ}

theorem integrals (g : Data ℓ u v ω a b) (α : ℝ) (ctrl : Quadratic.Controls B) :
    ‖(∑ q ∈ Icc (-1:ℤ) (⌈extent ℓ u a⌉+1), mode ℓ α u v ω a b q) - dual ℓ α u v ω a b‖ ≤
      200*price B (size ℓ u a)*(width ℓ u a+log (2+extent ℓ u a)) := by
  let S := Icc (-1:ℤ) (⌈extent ℓ u a⌉+1)
  let l := slope ℓ u v ω b
  let r := slope ℓ u v ω a
  have he := g.ba.trans (show 2*a ≤ 3*a by linarith only [g.pos])
  have hl := g.slope_range g.ab he
  have hr := g.slope_range (le_refl a) (g.ab.trans he)
  have clip : (S.filter fun q : ℤ => l ≤ q ∧ (q:ℝ) ≤ r) = Icc ⌈l⌉ ⌊r⌋ := by
    ext q
    simp only [S,mem_filter,mem_Icc,Int.ceil_le,Int.le_floor]
    refine ⟨And.right, fun h => ⟨⟨?_,?_⟩,h⟩⟩
    · have : 0 ≤ q := by exact_mod_cast (show (0:ℝ) ≤ q from hl.1.trans h.1)
      omega
    · have : (q:ℝ) ≤ (⌈extent ℓ u a⌉:ℝ) := h.2.trans (hr.2.trans (Int.le_ceil _))
      have : q ≤ ⌈extent ℓ u a⌉ := by exact_mod_cast this
      omega
  have hb := zero_lt_one.trans_le ctrl.1
  have hs := g.sp
  have hp : 0 ≤ price B (size ℓ u a) := by unfold price; positivity
  rw [dual,← clip,sum_filter,← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum (s:=S) (fun q _ => g.mode_error α q ctrl)).trans
  unfold cost
  rw [← mul_sum,sum_add_distrib]
  exact (mul_le_mul_of_nonneg_left (add_le_add (endpoint_sum g.ep g.wp hr.1 hr.2)
    (endpoint_sum g.ep g.wp hl.1 hl.2)) hp).trans_eq (by ring)

theorem integer_row {i j : ℤ} (g : Data ℓ u v ω i j) (α : ℝ) (ctrl : Quadratic.Controls B) :
    ‖(∑ k ∈ Icc i j, e (thirdPhase ℓ α u (-v) ω k)) - dual ℓ α u v ω i j‖ ≤
      errorBound B ℓ u i := by
  let E := extent ℓ u i
  have he : 1 ≤ E := g.ep
  have ij : i ≤ j := by exact_mod_cast g.ab
  have hl := log_nonneg (show 1 ≤ 2+E by linarith)
  have hp : ‖(∑ k ∈ Ioc i j, e (thirdPhase ℓ α u (-v) ω k)) -
      ∑ q ∈ Icc (-1:ℤ) (⌈E⌉+1), mode ℓ α u v ω i j q‖ ≤ 64*(1+log (2+E)) := by
    rcases ij.eq_or_lt with rfl|h
    · simp only [Ioc_self,sum_empty,mode,intervalIntegral.integral_same,sum_const_zero,
        sub_zero,norm_zero]
      positivity
    have h₁ {x : ℝ} (hx : x ∈ Set.Icc ((i:ℝ)+1/4) ((j:ℝ)+3/4)) :
        (i:ℝ) ≤ x ∧ x ≤ 3*i := by constructor <;> linarith only [hx.1,hx.2,g.ap,g.ba]
    have ht := Dual.Poisson.vanDerCorput_poisson_sharp (f:=thirdPhase ℓ α u (-v) ω)
      (f':=slope ℓ u v ω) (f'':=bend ℓ u ω) (α:=0) (β:=E) h (by linarith)
      (fun _ hx => (g.phase_jet α hx.1).continuousAt.continuousWithinAt)
      (fun _ hx => g.phase_jet α (h₁ hx).1)
      (fun _ hx => (g.slope_jet (h₁ hx).1).1)
      (fun _ hx => (g.slope_jet (h₁ hx).1).2.continuousWithinAt)
      (.inr fun _ hx => (g.bend_bound (h₁ hx).1 (h₁ hx).2).trans
        (neg_nonpos.mpr (div_nonneg g.sp.le (mul_nonneg (by norm_num) g.pos.le))))
      (fun _ hx => g.slope_range (h₁ hx).1 (h₁ hx).2)
    simpa only [mode,Int.floor_zero,zero_sub,sub_zero] using ht
  have h := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hp (g.integrals α ctrl))
  have hi : Icc i j = insert i (Ioc i j) := by
    ext n
    simp only [mem_Icc,mem_insert,mem_Ioc]
    omega
  rw [hi,sum_insert (by simp),add_sub_assoc]
  apply (norm_add_le _ _).trans
  rw [norm_e,errorBound]
  apply (add_le_add le_rfl h).trans
  unfold E at *
  linarith only [hl,g.wp]

end Data
end GaussCircle.Arc.Third
