module

public import GaussCircle.Dual.PairRatio
public import GaussCircle.CubicDerivative

/-! Van der Corput's second derivative estimate on the original harmonic
interval in [C, (4.12)]. We conjugate to make the curvature positive.
The estimate is useful before any stationary phase transformation. -/
set_option maxHeartbeats 1200000
@[expose] public noncomputable section
namespace GaussCircle.Dual.Pair
open Real Finset CommonPrime VanDerCorput

variable {T ρ U r k n V v : ℝ} {H : ℕ}

theorem harmonic_conj (f : ℝ → ℝ) (H : ℕ) :
    ‖∑ x ∈ Ico H (2*H), osc (f x)‖ =
    ‖∑ x ∈ Ico (H:ℤ) (2*H), e (-f x)‖ := by
  rw [← norm_star, star_sum]
  congr 1
  refine sum_bij (fun x _ => (x:ℤ)) ?_ (fun _ _ _ _ h => by omega) ?_ ?_
  · intro x hx
    apply mem_Ico.mpr
    exact_mod_cast mem_Ico.mp hx
  · intro x hx
    rw [mem_Ico] at hx
    exact ⟨x.toNat,mem_Ico.mpr (by omega),by omega⟩
  · intro x _
    rw [Int.cast_natCast,← osc_eq_e,osc_neg]

theorem InWindow.harmonic (w : InWindow T ρ U r k n H)
    (vp : 0 < V) (vl : V ≤ v) (vu : v ≤ 2*V) :
    ‖∑ x ∈ Ico H (2*H), osc (v*predictedShift T k n x)‖ ≤
      10^94*(H*√(V*r/H)+(√(V*r/H))⁻¹) := by
  let f := fun x => -(v*predictedShift T k n x)
  let g := fun x => -(v*harmonicSlope T k n x)
  let d := fun x => v*curvature T k n x
  let s := Ico (H:ℤ) (2*H)
  let D := √(V*r/H)
  have rp := w.rp
  have hp := w.hp
  have dp : 0 < D := by unfold D; positivity
  have vn := vp.trans_le vl
  have df (x : ℝ) (xp : 0 < x) : HasDerivAt f (g x) x :=
    (((predicted_jets T k n xp).1).const_mul v).neg
  have dg (x : ℝ) (xp : 0 < x) : HasDerivAt g (d x) x := by
    have h := (((predicted_jets T k n xp).2).const_mul v).neg
    rw [mul_neg,neg_neg] at h
    exact h
  have hc : Consecutive s := by
    intro i j l hi hl ij jl
    exact mem_Ico.mpr ⟨(mem_Ico.mp hi).1.trans ij,jl.trans_lt (mem_Ico.mp hl).2⟩
  have ins (i : ℤ) (hi : i ∈ s) : (H:ℝ) ≤ i ∧ (i:ℝ)+1 ≤ 2*H := by
    obtain ⟨a,b⟩ := mem_Ico.mp hi
    exact_mod_cast (show (H:ℤ) ≤ i ∧ i+1 ≤ 2*H by omega)
  rw [harmonic_conj (fun x => v*predictedShift T k n x)]
  refine (second_derivative s hc (Cubic.sample f) (A:=10^91) (δ:=D/100) (L:=H)
    (by positivity) (by norm_num) (by exact_mod_cast (show 1 ≤ H from Nat.cast_pos.mp hp))
    (fun i hi j hj _ => by linarith only [(ins i hi).1,(ins j hj).2]) ?_).trans ?_
  · intro i hi j hj hij
    have il := (ins i hi).1
    obtain ⟨x,hx,eq⟩ := Cubic.second_mvt df dg (hp.trans_le il) hij
    obtain ⟨a,b⟩ := w.curvature_bounds (il.trans hx.1) (hx.2.trans (ins j hj).2)
    have nn : 0 ≤ (j-i:ℝ) := sub_nonneg.mpr (by exact_mod_cast hij)
    have cn := lt_of_lt_of_le (by positivity) a
    unfold d at eq
    rw [eq,div_pow,show D^2 = V*r/H from Real.sq_sqrt (by positivity)]
    constructor
    · apply mul_le_mul_of_nonneg_right _ nn
      apply le_trans _ (mul_le_mul vl a (by positivity) vn.le)
      exact le_of_eq (by ring)
    · apply mul_le_mul_of_nonneg_right _ nn
      apply (mul_le_mul vu b cn.le (by positivity)).trans
      field_simp; norm_num
  · rw [inv_div,div_eq_mul_inv _ D]
    change _ ≤ 10^94*(H*D+D⁻¹)
    linarith only [mul_pos hp dp,inv_pos.mpr dp]

end GaussCircle.Dual.Pair
