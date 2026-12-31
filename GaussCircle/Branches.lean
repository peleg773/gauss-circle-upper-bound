module

public import GaussCircle.Remaining
public import GaussCircle.StandardBound
public import GaussCircle.Dual.RootPair
public import GaussCircle.Dual.Transfer
public import GaussCircle.Dual.WangTransfer
public import GaussCircle.Dual.PairBound
public import GaussCircle.CubicSieve

/-! Assemble all of §7 up to the adjusted lengths. The two sieves share
one arithmetic input. The cubic count and the B process are unconditional. -/
set_option maxHeartbeats 1000000
@[expose] public noncomputable section
namespace GaussCircle

theorem arithmetic_of_nonzero (src : Dual.Pair.NonzeroDyads) : Dual.FifthPairs :=
  Dual.Pair.arithmetic_pairs src

theorem middle_count (pairs : Dual.FifthPairs) : Dual.ArithmeticPairs := by
  intro η hη
  obtain ⟨A,ha,hs⟩ := pairs η hη
  refine ⟨A,ha,?_⟩
  intro T hT b H hh hr ω _
  obtain ⟨hl,hu,hm⟩ := hr
  exact hs T hT b H hh (by linarith) hu (by unfold h; linarith) ω

def CubicRange : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ D : ℝ, 0 < D ∧ ∀ T : ℝ, 4 ≤ T →
    ∀ (b : Block T) (H : ℕ), b.H = H → 9/14 ≤ b.p → 1/2 - 9*b.p/56 ≤ b.m → b.m ≤ m₀ b.p →
      b.S ≤ D*T^(θ+ε)

theorem cubic_of_moment (gm : Cubic.Moment) : CubicRange := by
  intro ε hε
  obtain ⟨A,ha,hs⟩ := Cubic.rows gm hε
  refine ⟨52428800000+1568*A,by positivity,?_⟩
  intro T hT b H hh lo ml mh
  apply Dual.block_of_rows b hT hh (by unfold θ; linarith [(b.parameters hT).2.1]) hε.le
  exact fun ω _ => hs b ω hT hh lo ml mh

/-- The actual intersection on which adjusted-length sampling remains
necessary, after applying all the preceding tests in §7. -/
def SampleRegion (p m : ℝ) : Prop :=
  9/14 < p ∧ p ≤ 29/42 ∧ 0.4 < m ∧ m ≤ 1/2 ∧ 1/12 < h p m ∧
    m₀ p < m ∧ z p m < edge p ∧ p + max (z p m) 0 < 5/7

def SampleEstimate : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ D : ℝ, 0 < D ∧ ∀ T : ℝ, 4 ≤ T →
    ∀ (b : Block T) (H : ℕ), b.H = H → SampleRegion b.p b.m → b.S ≤ D*T^(θ+ε)

/-- The small-m part of §7.3 after excluding the already settled harmonics. -/
def SmallMEstimate : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 4 ≤ T →
    ∀ (b : Block T) (H : ℕ), b.H = H → Remaining b.p b.m →
      9/14 ≤ b.p → b.m ≤ 0.4 → b.S ≤ C*T^(θ+ε)

/-- The route in the draft, via Trudgian–Yang. -/
theorem small_m_of_pair (ty : Dual.RootPair (18/199) (593/796)) : SmallMEstimate := by
  intro ε hε
  obtain ⟨D,hd,hD⟩ := Dual.block_of_pair ty ε hε
  refine ⟨D,hd,?_⟩
  intro T ht b H hh hr _ ml
  exact hD b ht hh (Dual.length_le b ht hr.2.1.le) (Dual.high_pair (b.parameters ht).2.1 ml)

/-- The extended Lemma 8 covers the same range. The condition h > 1/12
puts m above the diagonal threshold even at the largest p. -/
theorem small_m_of_range (gm : CubicRange) : SmallMEstimate := by
  intro ε hε
  obtain ⟨D,hd,hD⟩ := gm ε hε
  refine ⟨D,hd,?_⟩
  intro T ht b H hh hr lo ml
  have hi := (b.parameters ht).2.1
  have large := hr.2.2
  unfold h at large
  exact hD T ht b H hh lo (by linarith) (by unfold m₀ θ; linarith)

theorem small_m_of_cubic (gm : Cubic.Moment) : SmallMEstimate :=
  small_m_of_range (cubic_of_moment gm)

def LowEstimate : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 4 ≤ T →
    ∀ (b : Block T) (H : ℕ), b.H = H → Remaining b.p b.m →
      b.p ≤ 0.6255 → b.S ≤ C*T^(θ+ε)

theorem low_of_pair (hb : Dual.RootPair (1/100) (14/15)) : LowEstimate := by
  intro ε hε
  obtain ⟨A,ha,hA⟩ := Dual.block_of_pair hb ε hε
  refine ⟨A,ha,?_⟩
  intro T hT b H hH hr hl
  exact hA b hT hH (Dual.length_le b hT hr.2.1.le) (Dual.low_pair hl (b.parameters hT).1)

def RangeEstimate (P : ℝ → ℝ → Prop) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 4 ≤ T →
    ∀ (b : Block T) (H : ℕ), b.H = H → P b.p b.m → b.S ≤ C*T^(θ+ε)

theorem retained_of_cubic_range
    (low : LowEstimate)
    (wang : RangeEstimate Dual.Wang.Range)
    (middle : RangeEstimate Dual.middleRange)
    (high : SmallMEstimate)
    (gm : CubicRange)
    (std : Standard.Estimate)
    (sampled : SampleEstimate) : Prefix.RetainedEstimate θ := by
  intro ε hε
  obtain ⟨A,ha,hA⟩ := low ε hε
  obtain ⟨B,hb',hB⟩ := wang ε hε
  obtain ⟨C,hc,hC⟩ := middle ε hε
  obtain ⟨D,hd,hD⟩ := high ε hε
  obtain ⟨E,he,hE⟩ := gm ε hε
  obtain ⟨F,hf,hF⟩ := Standard.bound std ε hε
  obtain ⟨G,hg,hG⟩ := sampled ε hε
  let K := 100000000000+A+B+C+D+E+F+G
  have hk : 0 < K := by unfold K; positivity
  refine ⟨K,hk,?_⟩
  intro T hT f d hd'
  have ht : 1 ≤ T := by linarith
  have ht' : 0 < T := by linarith
  let b := Prefix.block f d (by linarith : 0 ≤ T) hd'
  have hH : b.H = d.H := rfl
  rw [Prefix.prefix_eq f d (by linarith) hd']
  change b.S ≤ K * T^(θ+ε)
  have lift {L : ℝ} (hl : L ≤ K) (hs : b.S ≤ L*T^(θ+ε)) : b.S ≤ K*T^(θ+ε) :=
    hs.trans (mul_le_mul_of_nonneg_right hl (by positivity))
  by_cases hr : Remaining b.p b.m
  · obtain ⟨mh,hi,_⟩ := b.parameters hT
    have hh := hr.2.2.le
    rcases le_or_gt b.p (9/14) with hu | lo
    · rcases le_total b.p 0.6255 with hl | hl
      · exact lift (by unfold K; linarith) (hA T hT b d.H hH hr hl)
      by_cases hw : b.m ≤ 0.4946 ∨ b.p ≤ 0.639
      · exact lift (by unfold K; linarith) (hB T hT b d.H hH ⟨hl,hu,hh,hw⟩)
      push Not at hw
      exact lift (by unfold K; linarith) (hC T hT b d.H hH ⟨hw.2.le,hu,hw.1.le⟩)
    rcases le_or_gt b.m 0.4 with ml | ml
    · exact lift (by unfold K; linarith) (hD T hT b d.H hH hr lo.le ml)
    rcases le_or_gt b.m (m₀ b.p) with h₀ | h₀
    · exact lift (by unfold K; linarith) (hE T hT b d.H hH lo.le (by linarith) h₀)
    by_cases hs : edge b.p ≤ z b.p b.m ∨ 5/7 ≤ b.p + max (z b.p b.m) 0
    · exact lift (by unfold K; linarith) (hF T hT b d.H hH lo.le hh ml h₀ hs)
    push Not at hs
    exact lift (by unfold K; linarith)
      (hG T hT b d.H hH ⟨lo,hi,ml,mh,hr.2.2,h₀,hs.1,hs.2⟩)
  · exact (outside_remaining b hT hr).trans (mul_le_mul (by unfold K; linarith)
      (Real.rpow_le_rpow_of_exponent_le ht (by linarith)) (by positivity) hk.le)

theorem retained_of_sieves
    (low : LowEstimate)
    (wang : RangeEstimate Dual.Wang.Range)
    (middle : RangeEstimate Dual.middleRange)
    (high : SmallMEstimate)
    (gm : Cubic.Moment)
    (std : Standard.Estimate)
    (sampled : SampleEstimate) : Prefix.RetainedEstimate θ := by
  exact retained_of_cubic_range low wang middle high (cubic_of_moment gm) std sampled

theorem retained_of_ranges
    (low : LowEstimate)
    (wa : Dual.Wang.Lemma22)
    (levels : Dual.LocalizedLevels)
    (nz : Dual.Pair.NonzeroDyads)
    (high : SmallMEstimate)
    (gm : Cubic.Moment)
    (std : Standard.Estimate)
    (sampled : SampleEstimate) : Prefix.RetainedEstimate θ := by
  have count := arithmetic_of_nonzero nz
  exact retained_of_sieves low (Dual.Wang.of_sources wa count)
    (Dual.middle_of_sources levels (middle_count count)) high gm std sampled

theorem retained_of_small_m
    (hb : Dual.RootPair (1/100) (14/15))
    (wa : Dual.Wang.Lemma22)
    (levels : Dual.LocalizedLevels)
    (nz : Dual.Pair.NonzeroDyads)
    (high : SmallMEstimate)
    (gm : Cubic.Moment)
    (std : Standard.Estimate)
    (sampled : SampleEstimate) : Prefix.RetainedEstimate θ :=
  retained_of_ranges (low_of_pair hb) wa levels nz high gm std sampled

theorem retained_of_branches
    (hb : Dual.RootPair (1/100) (14/15))
    (wa : Dual.Wang.Lemma22)
    (levels : Dual.LocalizedLevels)
    (nz : Dual.Pair.NonzeroDyads)
    (ty : Dual.RootPair (18/199) (593/796))
    (gm : Cubic.Moment)
    (std : Standard.Estimate)
    (sampled : SampleEstimate) : Prefix.RetainedEstimate θ :=
  retained_of_small_m hb wa levels nz (small_m_of_pair ty) gm std sampled

end GaussCircle
