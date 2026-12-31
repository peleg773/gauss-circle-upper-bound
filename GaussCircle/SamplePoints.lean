module

public import GaussCircle.SampleGrid

/-! The sampling input can be given on points alone. We construct
the rectangular cells and charge coincidences to close ordered pairs. -/
set_option maxHeartbeats 1000000
@[expose] public noncomputable section
namespace GaussCircle.Sampling

structure Points (T p m u W c η : ℝ) where
  k : ℝ
  N : ℝ
  R : ℝ
  K : ℝ
  L : ℝ
  arcs : ℕ
  scales : Scales T p m u c k N R K L
  x : Fin arcs → Arc.Point
  inside : ∀ i, x i ∈ Arc.window K (T^k) W
  number : (arcs:ℝ) ≤ c*T^(arcPower p m u k+η)
  spacing : (Sieve.pairCount (fun i j => Arc.Close K L (x i) (x j)):ℝ) ≤
    c*T^(pairPower p m u k+η)

variable {T p m u W c η A : ℝ}

def Points.raw (s : Points T p m u W c η) :=
  s.R^2 / (T^(h p m)*(T^s.k*s.R)) * ∑ i, Arc.peak s.K s.L W 0 (s.x i)

theorem Points.nonneg (s : Points T p m u W c η) (ht : 0 < T) : 0 ≤ s.raw :=
  mul_nonneg (by have := s.scales.r_pos; positivity)
    (Finset.sum_nonneg fun _ _ => Arc.peak_nonneg ..)

/-- The Farey-arc transformation, cardinality and close-pair estimates
before the choice of a grid. Repeated points are counted with multiplicity. -/
def PointArcs : Prop :=
  ∀ η : ℝ, 0 < η → ∃ W c : ℝ, 2 ≤ W ∧ 2 ≤ c ∧ ∀ T : ℝ, 4 ≤ T →
    ∀ (b : Block T) (H : ℕ), b.H = H → SampleRegion b.p b.m →
      let u := max (z b.p b.m) 0
      Adjusted b.p b.m u →
      ∃ (d : ℕ) (s : Fin d → Points T b.p b.m u W c η), (d:ℝ) ≤ c*T^η ∧
        b.S ≤ c*T^η * (T^(transform b.p b.m u) + ∑ i, (s i).raw)

theorem Scales.mono {k N R K L : ℝ} (s : Scales T p m u c k N R K L)
    (ht : 4 ≤ T) (hc : 2 ≤ c) (ha : c ≤ A) : Scales T p m u A k N R K L := by
  have cp : 0 < c := by linarith
  have tp : 0 < T := by linarith
  have rp := s.r_pos
  have np := s.n_pos
  have hr := Scales.retreat_ge ht u
  have hr' := zero_lt_one.trans_le hr
  have mono {a b : ℝ} (hb : 0 ≤ b) (hs : comparable c a b) : comparable A a b :=
    ⟨(div_le_div_of_nonneg_left hb cp ha).trans hs.1,
      hs.2.trans (mul_le_mul_of_nonneg_right ha hb)⟩
  exact ⟨s.k_nonneg,np,rp,s.k_pos,s.l_pos,mono (by positivity) s.dissection,
    mono (by positivity) s.modulus,s.denom.trans (mul_le_mul_of_nonneg_right ha (by positivity)),
    mono (by positivity) s.horizontal,mono (by positivity) s.vertical⟩

theorem Points.to_piece (s : Points T p m u W c η) (ht : 4 ≤ T)
    (hw : 2 ≤ W) (hc : 2 ≤ c) (hi : p ≤ 29/42) (hu : p+u ≤ 5/7)
    (ha : c ≤ A) (ha' : gridLoss W c ≤ A) :
    ∃ d : Piece T p m u W A η, d.raw = s.raw := by
  classical
  have tp : 0 < T := by linarith
  obtain ⟨P,C,hC,hP⟩ := obtain_cells ht hc hw hi hu s.scales
  obtain ⟨σ,hσ⟩ := C.assign s.x s.inside
  let R := fun i j => Arc.Close s.K s.L (s.x i) (s.x j)
  have hsame (i j) (h : σ i = σ j) : R i j :=
    Arc.same_cell s.scales.k_pos s.scales.l_pos hC (hσ i) (h.symm ▸ hσ j)
  have hs : (∑ j, Arc.multiplicity σ j ^ 2) ≤ A*T^(pairPower p m u s.k+η) :=
    (Arc.multiplicity_sq_le σ R hsame).trans
      (s.spacing.trans (mul_le_mul_of_nonneg_right ha (by positivity)))
  have hp := s.scales.r_pos
  refine ⟨⟨s.k,s.N,s.R,s.K,s.L,P,s.arcs,s.scales.mono ht hc ha,C,s.x,σ,hσ,hC,
    hP.trans (mul_le_mul_of_nonneg_right ha' (by unfold volume; positivity)),
    s.number.trans (mul_le_mul_of_nonneg_right ha (by positivity)),hs⟩,rfl⟩

theorem arcs_of_points (src : PointArcs) : Arcs := by
  intro η he
  obtain ⟨W,c,hw,hc,est⟩ := src η he
  let A := max c (gridLoss W c)
  have ha : c ≤ A := le_max_left ..
  refine ⟨W,A,hw,hc.trans ha,?_⟩
  intro T ht b H hh hregion u adj
  obtain ⟨d,s,hd,hb⟩ := est T ht b H hh hregion adj
  have tp : 0 < T := by linarith
  have hi := hregion.2.1
  have hu : b.p+u ≤ 5/7 := hregion.2.2.2.2.2.2.2.le
  choose g hg using fun i => (s i).to_piece ht hw hc hi hu ha (le_max_right ..)
  refine ⟨d,g,hd.trans (mul_le_mul_of_nonneg_right ha (by positivity)),?_⟩
  simp only [hg]
  exact hb.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right ha (by positivity))
    (add_nonneg (by positivity) (Finset.sum_nonneg fun i _ => (s i).nonneg tp)))

end GaussCircle.Sampling
