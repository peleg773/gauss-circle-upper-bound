module

public import GaussCircle.WhitneyTag
public import GaussCircle.WhitneyCount

/-! Pass from disjoint caps in a block to the ordered-pair assignment
needed on p. 21. No cardinality or pair bounds are supplied by the caller. -/
set_option maxHeartbeats 1200000
@[expose] public noncomputable section
namespace GaussCircle.Sieve.Separation.Whitney
open Finset

variable {J : ℕ} {s Δ K η : ℝ}

/-- Containment in a half-open interval on the k/J axis. -/
def Fits (S : Finset (Fin J)) (s : ℝ) : Prop :=
  ∃ a : ℝ, ∀ k ∈ S, a*J ≤ (k.val:ℝ)+1 ∧ (k.val:ℝ)+1 < (a+s)*J

theorem Fits.span {S : Finset (Fin J)} (h : Fits S s) {k l : Fin J} (hk : k ∈ S) (hl : l ∈ S) :
    |(k.val:ℝ)-l.val| ≤ J*s := by
  obtain ⟨a,hs⟩ := h
  exact abs_le.mpr (by constructor <;> linarith only [(hs k hk).1,(hs l hl).1,
    (hs k hk).2,(hs l hl).2])

structure Geometry (J : ℕ) (Δ K s : ℝ) where
  caps : Caps J
  disjoint : (↑caps : Set (Finset (Fin J))).PairwiseDisjoint id
  block : Fits (caps.biUnion id) s
  short : ∀ θ ∈ caps, Fits θ (K*widthA Δ)
  scale : 1 ≤ (J:ℝ)*s

structure Room (J : ℕ) (Δ K : ℝ) : Prop where
  jp : 0 < J
  dp : 0 < Δ
  size : 32 ≤ K
  count : (depth J:ℝ)+1 ≤ K

theorem room (jp : 0 < J) (dp : 0 < Δ) (ep : 0 < η) (cost : 32+2/η ≤ K) :
    Room J Δ (K*(J:ℝ)^η) := by
  have jp' : 0 < (J:ℝ) := Nat.cast_pos.mpr jp
  have u := Real.one_le_rpow (show 1 ≤ (J:ℝ) by exact_mod_cast jp) ep.le
  have bound := mul_le_mul_of_nonneg_right cost (zero_le_one.trans u)
  have a : (2:ℝ)^(Nat.log 2 J) ≤ J := by exact_mod_cast Nat.pow_log_le_self 2 jp.ne'
  have l := Real.log_le_log (by positivity) a
  rw [Real.log_pow] at l
  have two : (1:ℝ)/2 ≤ Real.log 2 := by
    linarith only [Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)]
  have c : (Nat.log 2 J:ℝ) ≤ 2/η*(J:ℝ)^η := by
    rw [div_mul_eq_mul_div, mul_div_assoc]
    linarith only [l,mul_le_mul_of_nonneg_left two (Nat.cast_nonneg (α:=ℝ) (Nat.log 2 J)),
      Real.log_le_rpow_div jp'.le ep]
  refine ⟨jp,dp,?_,?_⟩
  · exact le_trans (by linarith [show 0 < 2/η by positivity] : 32 ≤ K)
      (le_mul_of_one_le_right (by linarith [show 0 < 2/η by positivity]) u)
  · unfold depth
    push_cast
    linarith only [c,u,bound]

/-- Unoccupied scales have zero contribution. Clipping their labels
keeps the scale inequalities uniform. Every occupied label is unchanged. -/
def radius (Δ K s : ℝ) (i : Fin (depth J)) := min (mesh i.val) (min s (K*widthA Δ))

namespace Geometry
variable (g : Geometry J Δ K s)
include g

theorem spanning : ∀ θ ∈ g.caps, ∀ φ ∈ g.caps, ∀ k ∈ θ, ∀ l ∈ φ,
    |(k.val:ℝ)-l.val| ≤ J*s :=
  fun θ ht φ hf _ hk _ hl => g.block.span (mem_biUnion.mpr ⟨θ,ht,hk⟩)
    (mem_biUnion.mpr ⟨φ,hf,hl⟩)

theorem indices : (∑ θ ∈ g.caps, (θ.card:ℝ)) ≤ 2*J*s :=
  indices_le g.caps g.disjoint g.scale g.spanning

theorem occupied {θ : Finset (Fin J)} (hθ : θ ∈ g.caps) {k l : Fin J}
    (hk : k ∈ θ) (hl : l ∈ θ) {i : Fin (depth J)} (h : tag k l = some i) :
    radius Δ K s i = mesh i.val := by
  have lower := (tag_span h).2.1
  have jp : (0:ℝ) < J := Nat.cast_pos.mpr (Nat.zero_lt_of_lt k.isLt)
  exact min_eq_left (le_min
    (le_of_mul_le_mul_left (lower.le.trans (g.spanning θ hθ θ hθ k hk l hl)) jp)
    (le_of_mul_le_mul_left (lower.le.trans ((g.short θ hθ).span hk hl)) jp))

theorem positive (h : Room J Δ K) (i : Fin (depth J)) : 0 < radius Δ K s i := by
  have jp : (0:ℝ) < J := Nat.cast_pos.mpr h.jp
  have sp : 0 < s := pos_of_mul_pos_right (zero_lt_one.trans_le g.scale) jp.le
  have kp : 0 < K := by linarith only [h.size]
  have dp := h.dp
  exact lt_min (mesh_pos _) (lt_min sp (by unfold widthA; positivity))

theorem pairs (h : Room J Δ K) (i : Fin (depth J)) :
    pairMass g.caps tag (some i) ≤ K*(J:ℝ)^2*radius Δ K s i*s := by
  have rp := g.positive h i
  have sp : 0 < s := pos_of_mul_pos_right (zero_lt_one.trans_le g.scale) (Nat.cast_nonneg _)
  apply le_trans (mass_le g.caps tag i rp g.indices ?_)
  · gcongr
    exact h.size
  intro θ ht k hk l hl e
  rw [g.occupied ht hk hl e]
  exact ⟨(tag_span e).1,(tag_span e).2.2⟩

omit g in
def assignment (g : Geometry J Δ K s) (h : Room J Δ K) : Assignment J Δ K s where
  caps := g.caps
  n := depth J
  tag := tag
  r := radius Δ K s
  diagonal := fun _ _ _ _ _ _ => diagonal _ _
  indices := by
    have sp : 0 < s := pos_of_mul_pos_right (zero_lt_one.trans_le g.scale) (Nat.cast_nonneg _)
    apply g.indices.trans
    gcongr
    linarith only [h.size]
  count := h.count
  pos := g.positive h
  small := fun i => (min_le_right ..).trans (min_le_left ..)
  cap := fun i => (min_le_right ..).trans (min_le_right ..)
  pairs := g.pairs h

end Geometry
end GaussCircle.Sieve.Separation.Whitney
