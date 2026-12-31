module

public import GaussCircle.ArcRowCenter
public import GaussCircle.ArcRowScale
public import GaussCircle.ArcRowJet
public import GaussCircle.ArcQuadraticCenter
public import GaussCircle.ArcQuadraticIntegral

/-! A single spectral response independent of the row endpoints.
The cubic root and the phase correction use the notation of Lemma 7. -/
set_option maxHeartbeats 1300000
@[expose] public noncomputable section
namespace GaussCircle.Arc.Third
open Real Quadratic VanDerCorput

def rootZ (a : ℝ) :=
  if h : |a| ≤ 1/8 then (existsUnique_saddleRoot h).exists.choose else 1

def centerX (u d ω : ℝ) := kStar u d (rootZ (ω*d^2/u))

def shapeS (u d ω : ℝ) :=
  let z := rootZ (ω*d^2/u)
  2*(1-z)/z

def response (ℓ α u v ω q : ℝ) : ℂ :=
  let d := q/ℓ-v
  let X := centerX u d ω
  let s := shapeS u d ω
  (((√(ℓ*d*(1-s)/(2*X)))⁻¹:ℝ):ℂ) * e (thirdPhase ℓ α u d ω X - 1/8)

def mode (ℓ α u v ω a b q : ℝ) :=
  ∫ k in a..b, e (thirdPhase ℓ α u (-v) ω k - q*k)

variable {ℓ u v ω a b q : ℝ}
namespace Data
variable (g : Data ℓ u v ω a b)
include g

theorem stationary (h : slope ℓ u v ω b ≤ q ∧ q ≤ slope ℓ u v ω a) :
    let d := q/ℓ-v
    let X := centerX u d ω
    let s := shapeS u d ω
    0 < d ∧ X ∈ Set.Icc a b ∧ slope ℓ u v ω X = q ∧ |s| ≤ 1/16 ∧
      √u = d*√X*(1+s/2) ∧ ω*√u = s*d*X*√X ∧ |ω*d^2/u| ≤ 1/8 := by
  intro d X s
  have hc : ContinuousOn (slope ℓ u v ω) (Set.Icc a b) :=
    fun k hk => (g.slope_jet hk.1).1.continuousAt.continuousWithinAt
  obtain ⟨k,hk,eq⟩ := intermediate_value_Icc' g.ab hc h
  let z := 1-ω/(2*k)
  obtain ⟨dp,hz,he,heq,hs,hu,ho⟩ := g.center_eq hk eq
  have kp := g.pos.trans_le hk.1
  have hp : 0 < z := by linarith only [show 7/8 ≤ z from hz.1]
  have up := g.up
  have hω : |ω*d^2/u| ≤ 1/8 := by
    have he' : ω*d^2/u = ω*z^2/k := by
      change k = u/d^2*z^2 at heq
      rw [heq]
      change 0 < d at dp
      field_simp
    rw [he',abs_div,abs_of_pos kp,abs_mul,abs_of_nonneg (sq_nonneg z),div_le_iff₀ kp]
    have h2 : z^2 ≤ 2 := by nlinarith only [hp,show z ≤ 9/8 from hz.2]
    linarith only [mul_le_mul_of_nonneg_left h2 (abs_nonneg ω),g.small,hk.1,kp]
  have hz' : rootZ (ω*d^2/u) = z := by
    rw [rootZ,dite_eq_left hω]
    exact (existsUnique_saddleRoot hω).unique (existsUnique_saddleRoot hω).exists.choose_spec ⟨hz,he⟩
  have hx : X = k := by unfold X centerX; rw [hz']; exact heq.symm
  have hss : s = 2*(1-z)/z := by simp only [s,shapeS,hz']
  rw [hx,hss]
  exact ⟨dp,hk,eq,hs,hu,ho,hω⟩

theorem error_eq (α : ℝ) (h : slope ℓ u v ω b ≤ q ∧ q ≤ slope ℓ u v ω a) :
    let d := q/ℓ-v
    let X := centerX u d ω
    let s := shapeS u d ω
    ‖mode ℓ α u v ω a b q - response ℓ α u v ω q‖ =
      X*‖model s (ℓ*d*X) (√(a/X)) (√(b/X)) - main s (ℓ*d*X)‖ := by
  intro d X s
  obtain ⟨dp,hx,_,hs,hu,ho,_⟩ := g.stationary h
  have xp := g.pos.trans_le hx.1
  obtain ⟨ha,al,bl,_,ea,eb⟩ := g.normalized hx
  have eq := integral_eq ℓ α xp hs hu ho ha (al.trans bl)
  rw [ea,eb] at eq
  have he (k : ℝ) : thirdPhase ℓ α u (-v) ω k - q*k = thirdPhase ℓ α u d ω k := by
    have lp := g.lp
    unfold thirdPhase d
    field_simp
    ring
  have hm : response ℓ α u v ω q =
      (X:ℂ)*e (thirdPhase ℓ α u d ω X)*main s (ℓ*d*X) := by
    change (((√(ℓ*d*(1-s)/(2*X)))⁻¹:ℝ):ℂ) * e (thirdPhase ℓ α u d ω X - 1/8) = _
    rw [← amplitude (X:=X) (d:=d) (s:=s) g.lp dp xp hs,sub_eq_add_neg (thirdPhase ℓ α u d ω X),e_add,main]
    push_cast
    rw [neg_div]
    ring
  rw [mode,hm]
  simp_rw [he]
  rw [eq,← mul_sub,norm_mul,norm_mul,norm_e,mul_one,Complex.norm_real,
    Real.norm_of_nonneg xp.le]

end Data
end GaussCircle.Arc.Third
