module

public import GaussCircle.ArcMajorant
public import GaussCircle.ArcTorus

/-! Remove both integer interval cuts from the maximal tenth moment
without allowing arbitrary signs in the coefficients. -/
set_option maxHeartbeats 1400000
@[expose] public noncomputable section
namespace GaussCircle.Arc.Horizontal
open Finset

theorem Family.shift_cont (P : Family) (c : Site → ℂ) (v a b : ℝ) :
    Continuous (fun p : ℝ × ℝ => (P.maximal c (p.1-p.2*v+a) (p.2+b))^10) :=
  ((P.cont c).comp (show Continuous (fun p : ℝ × ℝ => (p.1-p.2*v+a,p.2+b)) by fun_prop)).pow 10

theorem transfer {ι : Type*} (P : Finset ι) (w dx dy : ι → ℝ) (wn : ∀ i ∈ P, 0 ≤ w i)
    (f g : Family) (c : Site → ℂ) (v : ℝ)
    (bound : ∀ x y, f.maximal c x y ≤
      ∑ i ∈ P, w i * g.maximal c (x+dx i) (y+dy i)) :
    mean (fun p => (f.maximal c (p.1-p.2*v) p.2)^10) ≤ (∑ i ∈ P, w i)^10*g.moment c := by
  let W := ∑ i ∈ P, w i
  let z (p : ℝ × ℝ) (i : ι) := g.maximal c (p.1-p.2*v+dx i) (p.2+dy i)
  let F (i : ι) (p : ℝ × ℝ) := w i * z p i^10
  have hc (i : ι) : Continuous (F i) :=
    continuous_const.mul (g.shift_cont c v (dx i) (dy i))
  have h : ∀ p : ℝ × ℝ, (f.maximal c (p.1-p.2*v) p.2)^10 ≤
      W^9 * ∑ i ∈ P, F i p := by
    intro p
    exact (pow_le_pow_left₀ (f.nonneg c _ _) (bound _ _) 10).trans
      (weighted_ten P w (z p) wn)
  have h₁ : Continuous (fun p : ℝ × ℝ => (f.maximal c (p.1-p.2*v) p.2)^10) := by
    simpa only [add_zero] using f.shift_cont c v 0 0
  have h₂ : Continuous (fun p : ℝ × ℝ => W^9 * ∑ i ∈ P, F i p) :=
    continuous_const.mul (continuous_finsetSum _ fun i _ => hc i)
  apply (mean_mono h₁ h₂ h).trans_eq
  rw [mean_mul,mean_sum (F:=F) (fun i _ => hc i)]
  have eq (i : ι) : mean (F i) = w i * g.moment c := by
    unfold F z
    rw [mean_mul,g.shear]
  simp only [eq,← sum_mul]
  unfold W
  ring

/-- The logarithmic cost is paid in the norm. Both maxima here are
taken pointwise, including the slope interval on the right. -/
theorem cut_moment {L : ℕ} (hL : 1 ≤ L) {v : ℝ} (hv : 0 ≤ v) (hu : v ≤ 1)
    {S : Finset Site} (bd : bounded S L) (c : Site → ℂ) :
    mean (fun p => ((cuts S v).maximal c (p.1-p.2*v) p.2)^10) ≤
      (logCost L)^10 * (angles S).moment c := by
  obtain ⟨P,w,dx,dy,wn,cost,est⟩ := pointwise hL hv hu bd
  exact (transfer P w dx dy wn (cuts S v) (angles S) c v (est c)).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sum_nonneg wn) cost 10)
      ((angles S).moment_nonneg c))

end GaussCircle.Arc.Horizontal
