module

public import GaussCircle.Moment
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.MeanInequalitiesPow

/-!
The retained moments on the padded grids of §§4–5. The exponent of t
is τ, i.e. t = W ^ τ. Each use of an analytic input may cost W ^ η.
The weights of the caps at level j are Dⱼ, extended by zero if needed.
-/
@[expose] public noncomputable section
namespace GaussCircle.Envelope

variable {ι : Type*} [Fintype ι] {W s τ η : ℝ}

structure Scale (W s τ η : ℝ) : Prop where
  base : 1 ≤ W
  lo : 0.434 ≤ s
  hi : s ≤ 0.62
  t : 0 ≤ τ
  loss : 0 ≤ η
  two : 2 ≤ W ^ η

theorem Scale.pos (h : Scale W s τ η) : 0 < W := lt_of_lt_of_le zero_lt_one h.base

/-- Absorb a binary sum into one power loss. -/
theorem Scale.add (h : Scale W s τ η) {x y a : ℝ} (hx : x ≤ W ^ a) (hy : y ≤ W ^ a) :
    x + y ≤ W ^ (a + η) := by
  rw [Real.rpow_add h.pos]
  have hp := Real.rpow_pos_of_pos h.pos a
  linarith [mul_le_mul_of_nonneg_left h.two hp.le]

structure Weights (ι : Type*) where
  wt : ι → ℝ
  nonneg : ∀ i, 0 ≤ wt i

namespace Weights

def avg (w : Weights ι) (f : ι → ℝ) := ∑ i, w.wt i * f i

variable (w : Weights ι)

theorem mono {f g : ι → ℝ} (h : ∀ i, f i ≤ g i) : w.avg f ≤ w.avg g :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (w.nonneg i)

theorem pos {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i) : 0 ≤ w.avg f :=
  Finset.sum_nonneg fun i _ => mul_nonneg (w.nonneg i) (hf i)

theorem scale (a : ℝ) (f : ι → ℝ) :
    w.avg (fun i => a * f i) = a * w.avg f := by
  simp only [avg, Finset.mul_sum, mul_left_comm a]

theorem add (f g : ι → ℝ) :
    w.avg (fun i => f i + g i) = w.avg f + w.avg g := by
  simp only [avg, mul_add, Finset.sum_add_distrib]

theorem const (hw : ∑ i, w.wt i = 1) (a : ℝ) : w.avg (fun _ => a) = a := by
  rw [avg, ← Finset.sum_mul, hw, one_mul]

theorem jensen (hw : ∑ i, w.wt i = 1) {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i)
    {p : ℝ} (hp : 1 ≤ p) : (w.avg f) ^ p ≤ w.avg fun i => f i ^ p :=
  Real.rpow_arith_mean_le_arith_mean_rpow _ _ _ (fun i _ => w.nonneg i)
    hw (fun i _ => hf i) hp

/-- Weighted Hölder at the exact dual exponents in §5.5. -/
theorem holder {f g : ι → ℝ} (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i) :
    w.avg (fun i => f i * g i) ≤
      (w.avg fun i => f i ^ 3) ^ (1/3 : ℝ) *
      (w.avg fun i => g i ^ (3/2 : ℝ)) ^ (2/3 : ℝ) := by
  let a := fun i => w.wt i ^ (1/3 : ℝ) * f i
  let b := fun i => w.wt i ^ (2/3 : ℝ) * g i
  have ha (i : ι) : 0 ≤ a i := mul_nonneg (Real.rpow_nonneg (w.nonneg i) _) (hf i)
  have hb (i : ι) : 0 ≤ b i := mul_nonneg (Real.rpow_nonneg (w.nonneg i) _) (hg i)
  have conj : Real.HolderConjugate 3 (3/2) := by rw [Real.holderConjugate_iff]; norm_num
  have he (i : ι) : a i * b i = w.wt i * (f i * g i) := by
    unfold a b
    rw [mul_mul_mul_comm, ← Real.rpow_add_of_nonneg (w.nonneg i) (by norm_num) (by norm_num),
      show (1/3 : ℝ) + 2/3 = 1 by norm_num, Real.rpow_one]
  have he₁ (i : ι) : a i ^ (3 : ℝ) = w.wt i * f i ^ 3 := by
    unfold a
    rw [Real.mul_rpow (Real.rpow_nonneg (w.nonneg i) _) (hf i),
      ← Real.rpow_mul (w.nonneg i), show (1/3 : ℝ) * 3 = 1 by norm_num,
      Real.rpow_one, Real.rpow_ofNat]
  have he₂ (i : ι) : b i ^ (3/2 : ℝ) = w.wt i * g i ^ (3/2 : ℝ) := by
    unfold b
    rw [Real.mul_rpow (Real.rpow_nonneg (w.nonneg i) _) (hg i),
      ← Real.rpow_mul (w.nonneg i), show (2/3 : ℝ) * (3/2) = 1 by norm_num, Real.rpow_one]
  simpa only [avg, he, he₁, he₂, show (1:ℝ)/(3/2) = 2/3 by norm_num] using
    Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ conj (fun i _ => ha i) (fun i _ => hb i)

end Weights

/-- Z(j,I,q) is the supremal q-th moment normalized by Mⱼ ^ (q/2).
The same finite index type may be used on all levels by padding. -/
structure Moments (ι : Type*) where
  grid : ℕ → Weights ι
  Z : ℕ → ℕ → ι → ℝ
  nonneg : ∀ j q i, 0 ≤ Z j q i

def Moments.total (m : Moments ι) (j q : ℕ) := (m.grid j).avg (m.Z j q)

def power (s : ℝ) (q : ℕ) := max (2 - 4*s) 0 + ((q:ℝ)-4)*s/2

def Order (q : ℕ) : Prop := 4 ≤ q ∧ q ≤ 10 ∧ Even q

/-- Proposition 5, the fourth moment times the remaining supremum
powers, and the level-two square-sum estimate before power mean.
A is the normalized cap supremum, rescaled by the implicit constant
in (10) and enlarged to at least one. The row weights are 1/B₃
on children. The column condition expresses D₂ / B₃ = D₃. -/
structure Terminal (m : Moments ι) (W s τ η : ℝ) where
  A : ι → ℝ
  one : ∀ i, 1 ≤ A i
  sixth : (m.grid 3).avg (fun i => A i ^ 6) ≤ W ^ (2*τ + η)
  farey : 1/2 < s → ∀ i, A i ≤ W ^ (1/3 - s/2)
  fourth : ∀ q, Order q → ∀ i,
    m.Z 3 q i ≤ W ^ (power s q + τ + η) * A i ^ ((q:ℝ)-4)
  row : ι → Weights ι
  mass : ∀ i, ∑ k, (row i).wt k = 1
  column : ∀ k, (m.grid 2).avg (fun i => (row i).wt k) ≤ (m.grid 3).wt k
  square : ∀ q, Order q → q ≤ 8 → ∀ i, m.Z 2 q i ≤
    W ^ η * ((row i).avg fun k => m.Z 3 q k ^ (2/(q:ℝ))) ^ ((q:ℝ)/2)

namespace Terminal

variable {m : Moments ι} (T : Terminal m W s τ η) (h : Scale W s τ η)
include T

theorem transfer {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i) :
    (m.grid 2).avg (fun i => (T.row i).avg f) ≤ (m.grid 3).avg f := by
  simp only [Weights.avg, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun k _ => by
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (T.column k) (hf k)

include h

/-- Power mean after square-sum decoupling. -/
theorem children {q : ℕ} (hq : Order q) (hq' : q ≤ 8) (i : ι) :
    m.Z 2 q i ≤ W ^ η * (T.row i).avg (m.Z 3 q) := by
  have h₄ : (4:ℝ) ≤ q := by exact_mod_cast hq.1
  refine (T.square q hq hq' i).trans (mul_le_mul_of_nonneg_left ?_
    (Real.rpow_nonneg h.pos.le _))
  have hj := (T.row i).jensen (T.mass i)
    (fun k => Real.rpow_nonneg (m.nonneg 3 q k) (2/(q:ℝ))) (show 1 ≤ (q:ℝ)/2 by linarith)
  have he : 2/(q:ℝ) * ((q:ℝ)/2) = 1 := by
    have : 0 < (q:ℝ) := by linarith
    field_simp
  simpa only [← Real.rpow_mul (m.nonneg 3 q _), he, Real.rpow_one] using hj

/-- Equation (25), including the tenth moment at the terminal level. -/
theorem terminal {q : ℕ} (hq : Order q) :
    m.total 3 q ≤ W ^ (power s q + 3*τ + 2*η) := by
  have h₁₀ : (q:ℝ) ≤ 10 := by exact_mod_cast hq.2.1
  have hw := Real.rpow_pos_of_pos h.pos (power s q + τ + η)
  calc
    _ ≤ (m.grid 3).avg (fun i => W ^ (power s q + τ + η) * T.A i ^ 6) := by
      apply Weights.mono
      intro i
      refine (T.fourth q hq i).trans (mul_le_mul_of_nonneg_left ?_ hw.le)
      rw [← Real.rpow_ofNat]
      exact Real.rpow_le_rpow_of_exponent_le (T.one i) (by linarith)
    _ ≤ W ^ (power s q + τ + η) * W ^ (2*τ + η) := by
      rw [Weights.scale]
      exact mul_le_mul_of_nonneg_left T.sixth hw.le
    _ = _ := by rw [← Real.rpow_add h.pos]; congr 1; ring

/-- The exponent of A on the right reaches six when q = 8. -/
theorem cap_three_halves {q : ℕ} (hq : Order q) (hq' : q ≤ 8) :
    (m.grid 3).avg (fun i => m.Z 3 q i ^ (3/2 : ℝ)) ≤
      W ^ ((power s q + τ + η)*(3/2) + 2*τ + η) := by
  have h₈ : (q:ℝ) ≤ 8 := by exact_mod_cast hq'
  have hw := Real.rpow_pos_of_pos h.pos (power s q + τ + η)
  have hv := Real.rpow_nonneg hw.le (3/2 : ℝ)
  calc
    _ ≤ (m.grid 3).avg (fun i => (W ^ (power s q + τ + η)) ^ (3/2 : ℝ) * T.A i ^ 6) := by
      apply Weights.mono
      intro i
      have ha := zero_le_one.trans (T.one i)
      refine (Real.rpow_le_rpow (m.nonneg 3 q i) (T.fourth q hq i) (by norm_num : (0:ℝ) ≤ 3/2)).trans ?_
      rw [Real.mul_rpow hw.le (Real.rpow_nonneg ha _), ← Real.rpow_mul ha]
      apply mul_le_mul_of_nonneg_left _ hv
      rw [← Real.rpow_ofNat]
      exact Real.rpow_le_rpow_of_exponent_le (T.one i) (by linarith)
    _ ≤ (W ^ (power s q + τ + η)) ^ (3/2 : ℝ) * W ^ (2*τ + η) := by
      rw [Weights.scale]
      exact mul_le_mul_of_nonneg_left T.sixth hv
    _ = _ := by rw [← Real.rpow_mul h.pos.le, ← Real.rpow_add h.pos]; congr 1; ring

/-- Equation (26). At level two, Jensen is applied before summing
over parents, so each terminal cap is charged its own weight. -/
theorem three_halves {j q : ℕ} (hj : j = 2 ∨ j = 3) (hq : Order q) (hq' : q ≤ 8) :
    ((m.grid j).avg (fun i => m.Z j q i ^ (3/2 : ℝ))) ^ (2/3 : ℝ) ≤
      W ^ (power s q + 3*τ + 3*η) := by
  let p : ℝ := 3/2
  have hp : 1 ≤ p := by norm_num [p]
  have hp₀ := zero_le_one.trans hp
  have h₃ := T.cap_three_halves h hq hq'
  have h₂ : (m.grid j).avg (fun i => m.Z j q i ^ p) ≤
      W ^ (η*p + ((power s q + τ + η)*p + 2*τ + η)) := by
    rcases hj with rfl | rfl
    · have hw := Real.rpow_pos_of_pos h.pos η
      have hv := Real.rpow_nonneg hw.le p
      have hf (i : ι) := Real.rpow_nonneg (m.nonneg 3 q i) p
      calc
        _ ≤ (m.grid 2).avg (fun i =>
            (W ^ η) ^ p * (T.row i).avg (fun k => m.Z 3 q k ^ p)) := by
          apply Weights.mono
          intro i
          refine (Real.rpow_le_rpow (m.nonneg 2 q i) (T.children h hq hq' i) hp₀).trans ?_
          rw [Real.mul_rpow hw.le ((T.row i).pos (m.nonneg 3 q))]
          exact mul_le_mul_of_nonneg_left ((T.row i).jensen (T.mass i) (m.nonneg 3 q) hp) hv
        _ ≤ (W ^ η) ^ p * W ^ ((power s q + τ + η)*p + 2*τ + η) := by
          rw [Weights.scale]
          exact mul_le_mul_of_nonneg_left ((T.transfer hf).trans h₃) hv
        _ = _ := by rw [← Real.rpow_mul h.pos.le, ← Real.rpow_add h.pos]
    · exact h₃.trans (Real.rpow_le_rpow_of_exponent_le h.base (by dsimp [p]; linarith [h.loss]))
  have hm := (m.grid j).pos (fun i => Real.rpow_nonneg (m.nonneg j q i) p)
  refine (Real.rpow_le_rpow hm h₂ (show (0:ℝ) ≤ 2/3 by norm_num)).trans ?_
  rw [← Real.rpow_mul h.pos.le]
  apply Real.rpow_le_rpow_of_exponent_le h.base
  dsimp [p]
  linarith [h.t, h.loss]

/-- Upper-range pointwise substitute for (26), with the entire
loss compared to the terminal moment shown explicitly. -/
theorem uniform {j q : ℕ} (hs : 1/2 < s) (hj : j = 2 ∨ j = 3)
    (hq : Order q) (hq' : q ≤ 8) (i : ι) :
    m.Z j q i ≤ W ^ (power s q + 2*(2/3 - s) + τ + 2*η) := by
  have h₈ : (q:ℝ) ≤ 8 := by exact_mod_cast hq'
  have h₄ : (4:ℝ) ≤ q := by exact_mod_cast hq.1
  have h₃ (k : ι) : m.Z 3 q k ≤ W ^ (power s q + 2*(2/3 - s) + τ + η) := by
    have ha := zero_le_one.trans (T.one k)
    refine (T.fourth q hq k).trans ?_
    calc
      _ ≤ W ^ (power s q + τ + η) * (W ^ (1/3 - s/2)) ^ ((q:ℝ)-4) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ha (T.farey hs k) (by linarith))
          (Real.rpow_nonneg h.pos.le _)
      _ ≤ _ := by
        rw [← Real.rpow_mul h.pos.le, ← Real.rpow_add h.pos]
        apply Real.rpow_le_rpow_of_exponent_le h.base
        nlinarith [mul_nonneg (sub_nonneg.mpr h₈) (show 0 ≤ 1/3 - s/2 by linarith [h.hi])]
  rcases hj with rfl | rfl
  · refine (T.children h hq hq' i).trans ?_
    have hm := (T.row i).mono h₃
    rw [Weights.const _ (T.mass i)] at hm
    refine (mul_le_mul_of_nonneg_left hm (Real.rpow_nonneg h.pos.le η)).trans_eq ?_
    rw [← Real.rpow_add h.pos]
    congr 1
    ring
  · exact (h₃ i).trans (Real.rpow_le_rpow_of_exponent_le h.base (by linarith [h.loss]))

end Terminal
end GaussCircle.Envelope
