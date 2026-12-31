module

public import GaussCircle.ArcHorizontal
public import GaussCircle.ArcCompletion

/-! Simultaneous majorant for all three cuts of Lemma 7, with
the angular maximum on the right and a fixed list of translations. -/
set_option maxHeartbeats 1400000
@[expose] public noncomputable section
namespace GaussCircle.Arc.Horizontal
open Finset CommonPrime

def logCost (L : ℕ) : ℝ :=
  (10*(1+Real.log (2*L+2)))*(10*(1+Real.log (2*((8*L^2:ℕ):ℝ)+2)))

theorem encode {S : Finset Site} {v : ℝ} {a b : ℤ}
    (order : ∀ p ∈ S, ∀ q ∈ S, lastLabel v p ≤ lastLabel v q ↔ code a b p ≤ code a b q)
    (I J : Interval) :
    ∃ l u m n : ℤ, ∀ c : Site → ℂ, ∀ x y : ℝ,
      poly (clip S v I J) c x y =
      ∑ p ∈ S, (if l ≤ p.2 ∧ p.2 ≤ u then (1:ℂ) else 0) *
        (if m ≤ code a b p ∧ code a b p ≤ n then (1:ℂ) else 0) * term c x y p := by
  classical
  obtain ⟨l,u,h₁⟩ := interval_label S (fun p => (p.2:ℝ)) Prod.snd
    (fun _ _ _ _ => Int.cast_le) I
  obtain ⟨m,n,h₂⟩ := interval_label S _ _ order J
  refine ⟨l,u,m,n,?_⟩
  intro c x y
  rw [poly,clip,sum_filter]
  refine sum_congr rfl fun p hp => ?_
  rw [h₁ p hp,h₂ p hp]
  split_ifs <;> simp_all only [one_mul,mul_one,mul_zero,zero_mul] <;> tauto

/-- Both grids, all weights and all translations are independent of
the three intervals, of the horizontal arguments and of the coefficients. -/
theorem pointwise {L : ℕ} (hL : 1 ≤ L) {v : ℝ} (hv : 0 ≤ v) (hu : v ≤ 1)
    {S : Finset Site} (bd : bounded S L) :
    ∃ (P : Finset (ℝ × ℝ)) (w dx dy : ℝ × ℝ → ℝ), (∀ i ∈ P, 0 ≤ w i) ∧
      (∑ i ∈ P, w i) ≤ logCost L ∧ ∀ (c : Site → ℂ) (x y : ℝ),
        (cuts S v).maximal c x y ≤
          ∑ i ∈ P, w i * (angles S).maximal c (x+dx i) (y+dy i) := by
  classical
  obtain ⟨a,b,_,_,_,_,cb,order⟩ := labels hL hv hu bd
  obtain ⟨F,f,fp,fs,hF⟩ := complete_interval L
  obtain ⟨G,g,gp,gs,hG⟩ := complete_interval (8*L^2)
  refine ⟨F ×ˢ G,fun i => f i.1*g i.2,fun i => i.1-i.2*a,fun i => i.2*b,?_,?_,?_⟩
  · intro i hi
    exact mul_nonneg (fp _ (mem_product.mp hi).1) (gp _ (mem_product.mp hi).2)
  · rw [sum_product]
    simp only [← mul_sum,← sum_mul]
    exact mul_le_mul fs gs (sum_nonneg gp) ((sum_nonneg fp).trans fs)
  intro c x y
  obtain ⟨K,I,J,eq⟩ := cuts_attained S v c x y
  let A := angular S K
  have sub : A ⊆ S := filter_subset _ _
  obtain ⟨l,u,m,n,enc⟩ := encode (S:=A) (a:=a) (b:=b) (v:=v)
    (fun p hp q hq => order p (sub hp) q (sub hq)) I J
  obtain ⟨d,hd,dval⟩ := hF l u
  obtain ⟨e,he,eval⟩ := hG m n
  have expansion : poly (clip A v I J) c x y =
      ∑ t ∈ F, ∑ z ∈ G, d t * e z * poly A c (x+t-z*a) (y+z*b) := by
    rw [enc c x y,← translation]
    refine sum_congr rfl fun p hp => ?_
    rw [dval p.2 (bd p (sub hp)).2,eval _ (cb p (sub hp))]
  rw [eq,expansion,sum_product]
  apply (norm_sum_le _ _).trans
  refine sum_le_sum fun t ht => (norm_sum_le _ _).trans (sum_le_sum fun z hz => ?_)
  rw [norm_mul,norm_mul,← add_sub_assoc]
  exact mul_le_mul (mul_le_mul (hd t ht) (he z hz) (_root_.norm_nonneg _) (fp t ht))
    (angle_le S c K _ _) (_root_.norm_nonneg _) (mul_nonneg (fp t ht) (gp z hz))

end GaussCircle.Arc.Horizontal
