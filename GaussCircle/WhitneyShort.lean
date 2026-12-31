module

public import GaussCircle.WhitneyPacking

/-! Short-scale estimate (41) from the interval moments and square-sum
decoupling on the occupied Whitney rectangles. -/
@[expose] public noncomputable section
namespace GaussCircle.Sieve.Separation.Whitney
open MeasureTheory Finset

variable {J : ℕ} {μ : Measure Point} {b : Fin J → ℂ}

/-- Both interval moments and the average of product moments use the
same measure as the decoupled sum. -/
def ShortInput (μ : Measure Point) (b : Fin J → ℂ) (S : Caps J)
    (i : Fin (depth J)) (N L : ℝ) : Prop :=
  (∀ R ∈ rects S i,
    (∫ x, ‖factor b (R.left i.val) x‖^20 ∂μ) ≤ L*(J*mesh i.val)^10 ∧
    (∫ x, ‖factor b (R.right i.val) x‖^20 ∂μ) ≤ L*(J*mesh i.val)^10) ∧
  (∫ x, ‖∑ R ∈ rects S i, R.weight b i.val x‖^11 ∂μ) ≤ L*N^(11/2:ℝ) *
    ((∑ R ∈ rects S i, ∫ x, ‖R.weight b i.val x‖^11 ∂μ) / (rects S i).card)

private theorem short_factor_bound {T : Finset (Fin J)} {r : ℝ}
    (hb : ∀ k, ‖b k‖ ≤ 1) (scale : 1 ≤ 4*J*r) (fit : Fits T r) (x : Point) :
    ‖factor b T x‖ ≤ 5*J*r := by
  calc
    _ ≤ ∑ _ ∈ T, (1:ℝ) := by
      refine norm_sum_le_of_le T fun k _ => ?_
      rw [norm_mul,norm_wave,mul_one]
      exact hb k
    _ = (T.card:ℝ) := by simp
    _ ≤ 5*J*r := by
      rcases T.eq_empty_or_nonempty with rfl | ht
      · rw [card_empty,Nat.cast_zero]
        linarith only [scale]
      have sub : T ⊆ Icc (T.min' ht) (T.max' ht) :=
        fun _ hk => mem_Icc.mpr ⟨min'_le _ _ hk, le_max' _ _ hk⟩
      have le : (T.min' ht).val ≤ (T.max' ht).val := min'_le _ _ (T.max'_mem ht)
      refine (Nat.cast_le.mpr (card_le_card sub)).trans ?_
      rw [Fin.card_Icc,Nat.cast_sub (Nat.le_succ_of_le le),Nat.cast_succ]
      linarith only [scale,(abs_le.mp (fit.span (T.max'_mem ht) (T.min'_mem ht))).2]

private theorem short_factor_integrable [IsFiniteMeasure μ] {T : Finset (Fin J)} {M : ℝ}
    (bound : ∀ x, ‖factor b T x‖ ≤ M) :
    Integrable (fun x => ‖factor b T x‖^20) μ := by
  have cont : Continuous (factor b T) :=
    continuous_finsetSum _ fun _ _ => continuous_const.mul (continuous_wave _)
  exact (integrable_const (M^20)).mono_nonneg (cont.norm.pow 20).aestronglyMeasurable
    (Filter.Eventually.of_forall fun _ => pow_nonneg (norm_nonneg _) _)
    (Filter.Eventually.of_forall fun x => pow_le_pow_left₀ (norm_nonneg _) (bound x) _)

theorem short_estimate [IsFiniteMeasure μ] {b : Fin J → ℂ} {S : Caps J}
    {i : Fin (depth J)} {N L : ℝ}
    (hb : ∀ k, ‖b k‖ ≤ 1) (np : 0 < N) (lp : 0 < L) (occ : (rects S i).Nonempty)
    (src : ShortInput μ b S i N L) :
    (∫ x, ‖pairSum b S tag (some i) x‖^11 ∂μ) ≤
      25*L^2*N^(11/2:ℝ)*(J*mesh i.val)^12 := by
  have scale : 1 ≤ 4*J*mesh i.val := by
    obtain ⟨R,hR⟩ := occ
    obtain ⟨k,_,l,_,t,_,_⟩ := mem_keys.mp (mem_sigma.mp hR).2
    obtain ⟨ne,_,hi⟩ := tag_span t
    refine le_trans ?_ hi
    exact_mod_cast (show 1 ≤ |(k.val:ℤ)-l.val| by rw [← not_lt,abs_lt]; omega)
  have per (R : Rect J) (hR : R ∈ rects S i) :
      (∫ x, ‖R.weight b i.val x‖^11 ∂μ) ≤ L*(J*mesh i.val)^10*(5*J*mesh i.val)^2 := by
    have left : ∀ x, ‖factor b (R.left i.val) x‖ ≤ 5*J*mesh i.val :=
      short_factor_bound hb scale (fibre_fits ..)
    have right : ∀ x, ‖factor b (R.right i.val) x‖ ≤ 5*J*mesh i.val :=
      short_factor_bound hb scale (fibre_fits ..)
    obtain ⟨bl,br⟩ := src.1 R hR
    simp only [Rect.weight,norm_mul,Complex.norm_conj]
    exact Separation.short_product (f := fun x => ‖factor b (R.left i.val) x‖)
      (g := fun x => ‖factor b (R.right i.val) x‖)
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) left right
      (short_factor_integrable left) (short_factor_integrable right) bl br
  have avg : (∑ R ∈ rects S i, ∫ x, ‖R.weight b i.val x‖^11 ∂μ) / (rects S i).card ≤
      L*(J*mesh i.val)^10*(5*J*mesh i.val)^2 := by
    apply (div_le_iff₀ (Nat.cast_pos.mpr (card_pos.mpr occ))).mpr
    refine (sum_le_sum per).trans_eq ?_
    rw [sum_const,nsmul_eq_mul,mul_comm]
  simp only [expand b S i]
  refine src.2.trans ((mul_le_mul_of_nonneg_left avg (by positivity :
    0 ≤ L*N^(11/2:ℝ))).trans_eq ?_)
  ring

end GaussCircle.Sieve.Separation.Whitney
