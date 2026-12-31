module

public import GaussCircle.VanDerCorputFourth
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Shift

/-! The discrete fourth derivative criterion follows from ordinary
derivative bounds by four applications of the real mean value theorem. -/
@[expose] public noncomputable section
namespace GaussCircle.VanDerCorput

def OnPositive (f g : ℝ → ℝ) := ∀ x : ℝ, 0 < x → HasDerivAt f (g x) x

private def delta (r : ℝ) (f : ℝ → ℝ) (x : ℝ) := f (x+r) - f x

private theorem OnPositive.shift {f g : ℝ → ℝ} (h : OnPositive f g) {r : ℝ} (hr : 0 < r) :
    OnPositive (delta r f) (delta r g) :=
  fun x hx => ((h (x+r) (add_pos hx hr)).comp_add_const x r).sub (h x hx)

private theorem OnPositive.slope {f g : ℝ → ℝ} (h : OnPositive f g) {x y : ℝ}
    (hx : 0 < x) (hxy : x ≤ y) :
    ∃ c ∈ Set.Icc x y, f y - f x = g c * (y-x) := by
  rcases hxy.eq_or_lt with rfl | hxy
  · exact ⟨x, ⟨le_rfl,le_rfl⟩, by ring⟩
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope f g hxy
    (fun z hz => (h z (hx.trans_le hz.1)).continuousAt.continuousWithinAt)
    (fun z hz => h z (hx.trans hz.1))
  exact ⟨c, ⟨hc.1.le,hc.2.le⟩, ((eq_div_iff (sub_pos.mpr hxy).ne').mp he).symm⟩

private theorem mean_four {f g u v w : ℝ → ℝ} (h₁ : OnPositive f g) (h₂ : OnPositive g u)
    (h₃ : OnPositive u v) (h₄ : OnPositive v w)
    {r t i j : ℤ} (hi : 0 < (i : ℝ)) (hij : i ≤ j) (hr : 0 < r) (ht : 0 < t) :
    ∃ x ∈ Set.Icc (i : ℝ) (↑(j+t+r : ℤ)+1),
      step (diff (diff (fun i => f i) r) t) j - step (diff (diff (fun i => f i) r) t) i =
        w x * r * t * ((j : ℝ)-i) := by
  have a : (0:ℝ) < r := by exact_mod_cast hr
  have b : (0:ℝ) < t := by exact_mod_cast ht
  have c : (0:ℝ) < 1 := by norm_num
  have ij : (i : ℝ) ≤ j := by exact_mod_cast hij
  obtain ⟨x,⟨ix,xj⟩,hx⟩ := (((h₁.shift a).shift b).shift c).slope hi ij
  obtain ⟨y,⟨xy,yx⟩,hy⟩ := ((h₂.shift a).shift b).slope (hi.trans_le ix)
    (show x ≤ x+1 by linarith)
  obtain ⟨z,⟨yz,zy⟩,hz⟩ := (h₃.shift a).slope (hi.trans_le (ix.trans xy))
    (show y ≤ y+(t : ℝ) by linarith)
  obtain ⟨q,⟨zq,qz⟩,hq⟩ := h₄.slope (hi.trans_le (ix.trans (xy.trans yz)))
    (show z ≤ z+(r : ℝ) by linarith)
  refine ⟨q, ⟨by linarith, by push_cast; linarith⟩, ?_⟩
  have hd (l : ℤ) : step (diff (diff (fun i => f i) r) t) l =
      delta 1 (delta t (delta r f)) l := by
    dsimp only [step, diff, delta]
    push_cast
    ring
  rw [hd, hd, hx, delta, hy, delta, hz, delta, hq]
  ring

theorem Fourth.of_derivatives {f g u v w : ℝ → ℝ}
    (h₁ : OnPositive f g) (h₂ : OnPositive g u) (h₃ : OnPositive u v) (h₄ : OnPositive v w)
    {R a b : ℝ} (ha : 0 < a) {s : Finset ℤ} (hs : ∀ i ∈ s, a ≤ (i : ℝ) ∧ (i : ℝ) ≤ b)
    (hw : ∀ x ∈ Set.Icc a (b+1), 1/(256*R^7) ≤ w x ∧ w x ≤ 1048576/R^7) :
    Fourth s (fun i => f i) R := by
  intro r t hr ht i hi j hj hij
  have hi' := (hs i (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).1).1
  have hj' := (hs (j+t+r) (Finset.mem_filter.mp (Finset.mem_filter.mp hj).2).2).2
  obtain ⟨x,⟨ix,xj⟩,he⟩ := mean_four h₁ h₂ h₃ h₄ (ha.trans_le hi') hij hr ht
  obtain ⟨hl,hu⟩ := hw x ⟨hi'.trans ix, xj.trans (by linarith)⟩
  have ij : 0 ≤ (j : ℝ)-i := sub_nonneg.mpr (by exact_mod_cast hij)
  have hp : 0 ≤ (r : ℝ) * t * ((j : ℝ)-i) := by positivity
  dsimp only
  rw [he]
  constructor
  · refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right hl hp).trans_eq (by ring))
    ring
  · refine le_trans (le_of_eq (by ring : w x * r * t * ((j : ℝ)-i) =
      w x * (r*t*((j : ℝ)-i)))) ((mul_le_mul_of_nonneg_right hu hp).trans_eq ?_)
    ring

end GaussCircle.VanDerCorput
