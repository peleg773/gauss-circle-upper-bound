module

public import GaussCircle.WhitneyLong
public import GaussCircle.WhitneyShort
public import GaussCircle.WhitneyThreshold
public import GaussCircle.WhitneyCone

/-! The outer inequality together with the two decoupling inputs of §6.
The order-15 and order-10 distribution functions are consequences.
At short scales only order-20 interval moments and decoupling at 11
are required. -/
set_option maxHeartbeats 1400000
@[expose] public noncomputable section
namespace GaussCircle.Sieve.Separation.Whitney
open MeasureTheory Set Dual.Wang

variable {J : ℕ} {D Δ K L A : ℝ}

def Projected (J : ℕ) (D Δ L : ℝ) : Prop :=
  ∀ b : Fin J → ℂ, (∀ k, ‖b k‖ ≤ 1) → (∀ k, k.val + 1 = J → b k = 0) →
    ∀ t : ℝ, 1 < t → ∃ μ : Measure Point, IsFiniteMeasure μ ∧ μ.real univ ≤ L ∧
      t^22 * probability J D Δ b t ≤ L * total μ b Δ L t ∧
      ∀ (d : Fin (level J Δ+1)) (j : Fin (2^d.val)) (i : Fin (depth J)),
        let S := pieces J (level J Δ) d.val j.val
        let N := mesh d.val / mesh i.val
        (rects S i).Nonempty →
        (D^(-(1/4:ℝ)) ≤ J*mesh i.val → LongInput μ b S i D Δ N L) ∧
        (J*mesh i.val < D^(-(1/4:ℝ)) → ShortInput μ b S i N L)

theorem separated_of_projections (hj : 0 < J) (hd : 0 < D) (hp : 0 < Δ)
    (hu : 4*D ≤ 1) (ha : 0 < A) (hl : 1 ≤ L) (lk : L ≤ K)
    (lc : longCost L A ≤ K) (sc : 25*L^2 ≤ K)
    (wa : ∀ i : Fin (depth J), D^(-(1/4:ℝ)) ≤ J*mesh i.val →
      FiveLevels (pad (J*mesh i.val)) D A)
    (src : Projected J D Δ L) : AnalyticCaps J D Δ K := by
  intro b hb last t ht
  obtain ⟨μ,fin,mass,outer,dec⟩ := src b hb last t ht
  have lp := zero_lt_one.trans_le hl
  refine ⟨μ,fin,mass.trans lk,?_,outer.trans (total_mono lp lk)⟩
  intro d j i S occ r s G
  have ne : (rects S i).Nonempty := by
    obtain ⟨θ,hθ,k,hk,l,hl,e⟩ := occ
    exact ⟨⟨θ,cell k i.val,cell l i.val⟩,
      Finset.mem_sigma.mpr ⟨hθ,mem_keys.mpr ⟨k,hk,l,hl,e,rfl,rfl⟩⟩⟩
  have np : 0 < s/r := div_pos (mesh_pos _) (mesh_pos _)
  have rp : 0 < r := mesh_pos _
  obtain ⟨long,short⟩ := dec d j i ne
  rcases le_or_gt (D^(-(1/4:ℝ))) (J*r) with h | h
  · left
    have est := long_estimate hj hd hp ha hu h (wa i h) hb np lp ne (long h)
    intro z hz
    refine (est z hz).trans ?_
    change longCost L A*(J*r)^15*(s/r)^(15/2:ℝ)/z^15 +
      longCost L A*(J*r)^5*(s/r)^5/D/z^10 ≤ _
    gcongr
  · right
    refine ⟨h.le.trans (le_mul_of_one_le_left (by positivity) (hl.trans lk)),?_⟩
    apply (short_estimate hb np lp ne (short h)).trans
    change 25*L^2*(s/r)^(11/2:ℝ)*(J*r)^12 ≤ _
    gcongr

end GaussCircle.Sieve.Separation.Whitney
