module

public import GaussCircle.ArcRectangle
public import GaussCircle.SampleOrder
public import GaussCircle.SampleScales

/-! Denominator blocks in §7. Each block has actual sampling points,
a cell partition, the number of arcs and a collision count with multiplicities.
The geometric conditions, the Farey-arc transformation and the spacing
bounds are required in the input, as are the maximal norm estimates. -/
set_option maxHeartbeats 1200000
@[expose] public noncomputable section
namespace GaussCircle.Sampling
open Real GaussCircle.Dual

structure Piece (T p m u W c η : ℝ) where
  k : ℝ
  N : ℝ
  R : ℝ
  K : ℝ
  L : ℝ
  P : ℕ
  arcs : ℕ
  scales : Scales T p m u c k N R K L
  cells : Arc.Cells (Fin P) K (T^k) W
  x : Fin arcs → Arc.Point
  assign : Fin arcs → Fin P
  inside : ∀ i, x i ∈ cells.cell (assign i)
  rectangular : Arc.Rectangular cells L
  population : (P:ℝ) ≤ c * volume (T^(h p m)) N R (T^k*R)
  number : (arcs:ℝ) ≤ c*T^(arcPower p m u k+η)
  spacing : (∑ j, Arc.multiplicity assign j ^ 2) ≤ c*T^(pairPower p m u k+η)

variable {T p m u W c η : ℝ}

def Piece.raw (s : Piece T p m u W c η) :=
  s.R^2 / (T^(h p m)*(T^s.k*s.R)) * ∑ i, Arc.peak s.K s.L W 0 (s.x i)

/-- The reduction to sampled arcs, the geometry of their
rectangular cells and the two spacing estimates. The number of denominator
blocks is allowed an arbitrarily small power loss. -/
def Arcs : Prop :=
  ∀ η : ℝ, 0 < η → ∃ W c : ℝ, 2 ≤ W ∧ 2 ≤ c ∧ ∀ T : ℝ, 4 ≤ T →
    ∀ (b : Block T) (H : ℕ), b.H = H → SampleRegion b.p b.m →
      let u := max (z b.p b.m) 0
      Adjusted b.p b.m u →
      ∃ (d : ℕ) (s : Fin d → Piece T b.p b.m u W c η), (d:ℝ) ≤ c*T^η ∧
        b.S ≤ c*T^η * (T^(transform b.p b.m u) + ∑ i, (s i).raw)

/-- Order-specific estimates for the normalized prefix norms of §7.1,
at the adjusted lengths. These include the third transformation when
using Lemma 7. There is no lattice count in this input. -/
def Norms (o : Order) : Prop :=
  ∀ W c : ℝ, 2 ≤ W → 2 ≤ c → ∀ η : ℝ, 0 < η → ∃ A T₀ : ℝ, 0 < A ∧ 1 ≤ T₀ ∧
    ∀ T : ℝ, 4 ≤ T → T₀ ≤ T →
    ∀ p m : ℝ, SampleRegion p m → select p = o →
      let u := max (z p m) 0
      Adjusted p m u → o.allowed p m u →
      ∀ k N R K L : ℝ, Scales T p m u c k N R K L →
        Arc.norm o.q K L (T^k) W ≤ A*T^(k+o.loss p u+η)

theorem enlarge {f a A C : ℝ} (ht : 1 ≤ T) (hs : Size T f A a)
    (hC : A ≤ C) (he : 0 ≤ η) : Size T f C (a+η) := by
  have ht' : 0 < T := by linarith
  exact ⟨hs.nonneg,hs.pos.trans_le hC,(hs.weaken ht (le_add_of_nonneg_right he)).le.trans
    (mul_le_mul_of_nonneg_right hC (by positivity))⟩

theorem Piece.bound (s : Piece T p m u W c η) (ht : 4 ≤ T) (hW : 2 ≤ W) (hc : 2 ≤ c)
    (he : 0 < η) {C : ℝ} (hc' : c^9 ≤ C) (o : Order)
    (hn : Arc.norm o.q s.K s.L (T^s.k) W ≤ C*T^(s.k+o.loss p u+η))
    (hθ : sample o.q p m u 0 + o.loss p u ≤ θ) :
    s.raw ≤ (16*16*C^5)*T^(θ+5*η) := by
  have hb : 1 ≤ T := by linarith
  have ht' : 0 < T := by linarith
  have hc₁ : 1 ≤ c := by linarith
  have cp : 0 < c := by linarith
  have hcp : c ≤ C := (le_self_pow₀ hc₁ (by decide : (9:ℕ) ≠ 0)).trans hc'
  have hw := s.scales
  have hf := enlarge hb (hw.front_size ht hc₁)
    ((pow_le_pow_right₀ hc₁ (by decide : 2 ≤ (9:ℕ))).trans hc') he.le
  have hP : Size T (s.P:ℝ) (c^9) (volumePower p m u s.k) := by
    have hv := (hw.volume_size ht hc₁).apply_constant cp
    rw [show c*c^8 = c^9 by ring] at hv
    exact ⟨by positivity,hv.pos,s.population.trans hv.le⟩
  have hv := enlarge hb hP hc' he.le
  have ha : Size T (s.arcs:ℝ) C (arcPower p m u s.k+η) :=
    ⟨by positivity,cp.trans_le hcp,
      s.number.trans (mul_le_mul_of_nonneg_right hcp (by positivity))⟩
  let B := ∑ j, Arc.multiplicity s.assign j ^ 2
  have hB : Size T B C (pairPower p m u s.k+η) :=
    ⟨Finset.sum_nonneg fun _ _ => sq_nonneg _,cp.trans_le hcp,
      s.spacing.trans (mul_le_mul_of_nonneg_right hcp (by positivity))⟩
  have hd : Size T (Arc.norm o.q s.K s.L (T^s.k) W) C (s.k+o.loss p u+η) :=
    ⟨Arc.norm_nonneg ..,cp.trans_le hcp,hn⟩
  have hs := contribution hb o.ge hw.k_nonneg (hc₁.trans hcp) he hf hv ha hB hd hθ
  have hq := o.ge
  have hloc := Arc.local_of_rectangular hw.k_pos hw.l_pos (by positivity) hW s.rectangular
  have h := Arc.sampling hw.k_pos hw.l_pos (by positivity) hW
    (by linarith : 2 ≤ o.q) s.cells s.x s.assign s.inside (by norm_num) hloc
    (le_refl B)
  rw [Fintype.card_fin,Fintype.card_fin] at h
  have hr := hw.r_pos
  unfold Piece.raw
  apply (mul_le_mul_of_nonneg_left h (by positivity :
    0 ≤ s.R^2/(T^(GaussCircle.h p m)*(T^s.k*s.R)))).trans
  rw [mul_assoc (16*16:ℝ) (C^5)]
  apply le_trans _ (mul_le_mul_of_nonneg_left hs (by positivity : (0:ℝ) ≤ 16*16))
  unfold term prefactor
  exact le_of_eq (by ring)

end GaussCircle.Sampling
