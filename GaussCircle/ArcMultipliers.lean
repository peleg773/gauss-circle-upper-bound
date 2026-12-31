module

public import GaussCircle.ArcHorizontal
public import GaussCircle.ArcAbel

/-! Multipliers for the maximal horizontal sum. The same list of cuts
is used before and after each application of Abel summation. -/
set_option maxHeartbeats 1200000
@[expose] public noncomputable section
namespace GaussCircle.Arc.Horizontal
open Real Finset CommonPrime
open scoped Classical

def selected (S : Finset Site) (v : ℝ) (J : Cuts) := clip (angular S J.1) v J.2.1 J.2.2

theorem selected_sub (S : Finset Site) (v : ℝ) (J : Cuts) : selected S v J ⊆ S :=
  (filter_subset _ _).trans (filter_subset _ _)

def Controls (S : Finset Site) (v : ℝ) (z : Site → ℂ) (D : ℝ) : Prop :=
  ∀ J : Cuts, ‖∑ p ∈ selected S v J, z p‖ ≤ D

structure Multiplier (S : Finset Site) (v : ℝ) (f : Site → ℂ) (B : ℝ) : Prop where
  nn : 0 ≤ B
  apply : ∀ z : Site → ℂ, ∀ D : ℝ, 0 ≤ D → Controls S v z D →
    Controls S v (fun p => f p * z p) (B*D)

namespace Multiplier
variable {S : Finset Site} {v B D : ℝ} {f g : Site → ℂ}

theorem congr (h : Multiplier S v f B) (he : ∀ p ∈ S, f p = g p) :
    Multiplier S v g B := by
  refine ⟨h.nn,fun z M mp hz J => ?_⟩
  have eq : (∑ p ∈ selected S v J, g p*z p) = ∑ p ∈ selected S v J, f p*z p :=
    sum_congr rfl fun p hp => congrArg (fun x => x*z p) (he p (selected_sub S v J hp)).symm
  rw [eq]
  exact h.apply z M mp hz J

theorem constant (S : Finset Site) (v : ℝ) (a : ℂ) {B : ℝ} (h : ‖a‖ ≤ B) :
    Multiplier S v (fun _ => a) B := by
  have nn := (_root_.norm_nonneg a).trans h
  refine ⟨nn,fun z M _ hz J => ?_⟩
  rw [← mul_sum,norm_mul]
  exact mul_le_mul h (hz J) (_root_.norm_nonneg _) nn

theorem mul (h : Multiplier S v f B) (k : Multiplier S v g D) :
    Multiplier S v (fun p => f p*g p) (B*D) := by
  refine ⟨mul_nonneg h.nn k.nn,fun z M mp hz J => ?_⟩
  simp_rw [mul_assoc]
  exact h.apply _ _ (mul_nonneg k.nn mp) (k.apply _ _ mp hz) J

theorem pow (h : Multiplier S v f B) (n : ℕ) :
    Multiplier S v (fun p => f p^n) (B^n) := by
  induction n with
  | zero => simpa using constant S v 1 (le_of_eq (norm_one (α:=ℂ)))
  | succ n ih => simpa only [pow_succ] using ih.mul h

theorem exp (h : Multiplier S v f B) :
    Multiplier S v (fun p => Complex.exp (f p)) (Real.exp B) := by
  refine ⟨(Real.exp_pos _).le,fun z M mp hz J => ?_⟩
  let A := selected S v J
  have h₁ (p : Site) (_ : p ∈ A) : HasSum (fun n : ℕ => f p^n/(n.factorial:ℂ)*z p)
      (Complex.exp (f p)*z p) := by
    rw [Complex.exp_eq_exp_ℂ]
    exact (NormedSpace.expSeries_div_hasSum_exp (f p)).mul_right _
  have h₂ : HasSum (fun n : ℕ => B^n/(n.factorial:ℝ)*M) (Real.exp B*M) := by
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp B).mul_right _
  apply (hasSum_sum h₁).norm_le_of_bounded h₂
  intro n
  simp only [div_mul_eq_mul_div,← sum_div,norm_div,Complex.norm_natCast]
  exact div_le_div_of_nonneg_right ((h.pow n).apply z M mp hz J) (by positivity)

theorem oscillation {a : Site → ℝ} (h : Multiplier S v (fun p => (a p:ℂ)) B) :
    Multiplier S v (fun p => osc (a p)) (Real.exp (B*(2*π))) := by
  have e : ‖(2*π*Complex.I:ℂ)‖ ≤ 2*π := by
    rw [norm_mul,norm_mul,Complex.norm_I,Complex.norm_real,Real.norm_of_nonneg Real.pi_pos.le]
    norm_num
  exact (h.mul (constant S v _ e)).exp

theorem maximal (h : Multiplier S v f B) (c : Site → ℂ) (x y : ℝ) :
    (cuts S v).maximal (fun p => f p*c p) x y ≤ B*(cuts S v).maximal c x y := by
  have hc : Controls S v (term c x y) ((cuts S v).maximal c x y) := fun J =>
    le_sup' (fun A => ‖poly A c x y‖) (show selected S v J ∈ (cuts S v).sets from
      mem_family.mpr ⟨J,rfl⟩)
  obtain ⟨J,I,K,e⟩ := cuts_attained S v (fun p => f p*c p) x y
  rw [e,poly]
  simpa only [selected,term,mul_assoc] using
    h.apply _ _ ((cuts S v).nonneg c x y) hc (J,I,K)

end Multiplier
end GaussCircle.Arc.Horizontal
