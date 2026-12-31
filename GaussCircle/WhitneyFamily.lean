module

public import GaussCircle.WhitneyGrid
public import GaussCircle.Separation

/-! The three analytic estimates of §6 on the explicit partition.
Neither the set of scales nor the assignment of pairs is a parameter. -/
set_option maxHeartbeats 900000
@[expose] public noncomputable section
namespace GaussCircle.Sieve.Separation.Whitney
open MeasureTheory Set

variable {J : ℕ} {D Δ K : ℝ}

def square (b : Fin J → ℂ) (Δ : ℝ) (d j : ℕ) : Point → ℝ :=
  squareFunction b (pieces J (level J Δ) d j)

def product (b : Fin J → ℂ) (Δ : ℝ) (d j : ℕ) (i : Fin (depth J)) (y : Point) :=
  ‖pairSum b (pieces J (level J Δ) d j) tag (some i) y‖

def total (μ : Measure Point) (b : Fin J → ℂ) (Δ K t : ℝ) :=
  ∑ d : Fin (level J Δ+1), ∑ j : Fin (2^d.val),
    upperMoment μ (square b Δ d.val j.val) (t^2 * mesh d.val ^ 2 / K)

/-- The analytic estimates (39) and (41) at occupied scales only. -/
def Separated (μ : Measure Point) (b : Fin J → ℂ) (D Δ K : ℝ) : Prop :=
  ∀ (d : Fin (level J Δ+1)) (j : Fin (2^d.val)) (i : Fin (depth J)),
    let S := pieces J (level J Δ) d.val j.val
    (∃ θ ∈ S, ∃ k ∈ θ, ∃ l ∈ θ, tag k l = some i) →
    let r := mesh i.val
    let s := mesh d.val
    let G := product b Δ d.val j.val i
    TwoTails μ G (K*((J:ℝ)*r)^15*(s/r)^(15/2:ℝ)) (K*((J:ℝ)*r)^5*(s/r)^5/D) ∨
    ((J:ℝ)*r ≤ K * D^(-(1/4:ℝ)) ∧
      (∫ x, G x ^ 11 ∂μ) ≤ K * (s/r)^(11/2:ℝ) * ((J:ℝ)*r)^12)

/-- The outer inequality (37) and separation bounds on the same measure. -/
def AnalyticCaps (J : ℕ) (D Δ K : ℝ) : Prop :=
  ∀ b : Fin J → ℂ, (∀ k, ‖b k‖ ≤ 1) → (∀ k, k.val + 1 = J → b k = 0) →
    ∀ t : ℝ, 1 < t → ∃ μ : Measure Point, IsFiniteMeasure μ ∧ μ.real univ ≤ K ∧
      Separated μ b D Δ K ∧ t^22 * probability J D Δ b t ≤ K * total μ b Δ K t

theorem estimates (h : Room J Δ K) (hA : 2 ≤ K*widthA Δ*J) (dp : 0 < D)
    {μ : Measure Point} {b : Fin J → ℂ} (est : Separated μ b D Δ K)
    (d : Fin (level J Δ+1)) (j : Fin (2^d.val)) :
    ((grid h hA d j).assignment h).Estimates μ D b := by
  intro i
  change Fin (depth J) at i
  let S := pieces J (level J Δ) d.val j.val
  let G := product b Δ d.val j.val i
  let r := radius Δ K (mesh d.val) i
  let s := mesh d.val
  change TwoTails μ G (K*((J:ℝ)*r)^15*(s/r)^(15/2:ℝ)) (K*((J:ℝ)*r)^5*(s/r)^5/D) ∨
    ((J:ℝ)*r ≤ K * D^(-(1/4:ℝ)) ∧
      (∫ x, G x ^ 11 ∂μ) ≤ K * (s/r)^(11/2:ℝ) * ((J:ℝ)*r)^12)
  by_cases occ : ∃ θ ∈ S, ∃ k ∈ θ, ∃ l ∈ θ, tag k l = some i
  · have e := est d j i occ
    obtain ⟨θ,ht,k,hk,l,hl,hkl⟩ := occ
    have eq : r = mesh i.val := (grid h hA d j).occupied ht hk hl hkl
    rw [eq]
    exact e
  · have z (y : Point) : G y = 0 := by
      unfold G product pairSum grouped
      apply norm_eq_zero.mpr
      refine Finset.sum_eq_zero fun θ ht => Finset.sum_eq_zero fun k hk =>
        Finset.sum_eq_zero fun l hl => ?_
      exact ite_eq_right (fun e => occ ⟨θ,ht,k,hk,l,hl,e⟩)
    left
    intro u hu
    have empty : {x | u < G x} = ∅ := Set.eq_empty_iff_forall_notMem.mpr
      (fun x => by simp [z,not_lt_of_ge hu.le])
    rw [empty,measureReal_empty]
    have rp : 0 < r := (grid h hA d j).positive h i
    have sp : 0 < s := mesh_pos _
    have kp : 0 < K := by linarith only [h.size]
    positivity

theorem outer (h : Room J Δ K) (hA : 2 ≤ K*widthA Δ*J) (dp : 0 < D)
    (src : AnalyticCaps J D Δ K) : OuterEstimate J D Δ K := by
  intro b hb last t ht
  obtain ⟨μ,fin,mass,est,lev⟩ := src b hb last t ht
  have count : (↑(level J Δ+1):ℝ) ≤ K := by
    have a : level J Δ+1 ≤ depth J := by unfold depth; have := level_le J Δ; omega
    exact (Nat.cast_le.mpr a).trans (by linarith only [h.count])
  let a : Family J b D Δ K :=
    { μ := μ
      finite := fin
      mass := mass
      n := level J Δ+1
      count := count
      s := fun d => mesh d.val
      m := fun d => 2^d.val
      assignment := fun i j => (grid h hA i j).assignment h
      pos := fun _ => mesh_pos _
      unit := fun i => by unfold mesh; exact (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))
      packing := fun i => by
        push_cast
        rw [mesh,mul_one_div,div_self (by positivity)]
        linarith only [h.size]
      estimates := estimates h hA dp est }
  exact ⟨a,lev⟩

end GaussCircle.Sieve.Separation.Whitney
