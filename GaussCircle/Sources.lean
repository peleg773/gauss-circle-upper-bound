module

public import GaussCircle.Remaining
public import GaussCircle.Dual.Transfer
public import GaussCircle.Cubic

/-! A second route to Theorem 1. Use the verified parts of the two
branches with the most detailed reductions. The source hypotheses
remain explicit arguments of the main theorem. -/
@[expose] public noncomputable section
namespace GaussCircle

def cubicRange (p m : ℝ) : Prop := 9/14 ≤ p ∧ 0.4 ≤ m ∧ m ≤ m₀ p

/-- Equation (46), before bounding the number of pairs. -/
def CubicReduction : Prop :=
  ∀ η : ℝ, 0 < η → ∃ A C : ℝ, 0 < A ∧ 1 ≤ C ∧ ∀ T : ℝ, 4 ≤ T →
    ∀ b : Block T, cubicRange b.p b.m →
      let J := Cubic.J T b.p b.m
      b.S ≤ A*T^η * Cubic.rhs46 T b.p b.m (C/J^2) (2*C/J^3)

theorem cubic_of_reduction (red : CubicReduction) :
    ∀ ε : ℝ, 0 < ε → ∃ D : ℝ, 0 < D ∧ ∀ T : ℝ, 4 ≤ T →
      ∀ b : Block T, cubicRange b.p b.m → b.S ≤ D*T^(θ+ε) := by
  intro ε hε
  obtain ⟨A,C,hA,hC,H⟩ := red (ε/2) (half_pos hε)
  have hsp := Cubic.spacingConstant_ge hC
  have hsp' : 0 < Cubic.spacingConstant C := by linarith
  have hc : 0 < C := by linarith
  refine ⟨A*(1+Cubic.spacingConstant C)*(1+(ε/2)⁻¹),by positivity,?_⟩
  intro T hT b hr
  obtain ⟨lo,ml,mh⟩ := hr
  have h := Cubic.lemma8_of_46 b hT lo ml mh hA.le (half_pos hε) hC
    (by positivity : 0 ≤ C/(Cubic.J T b.p b.m)^2) le_rfl le_rfl (H T hT b ⟨lo,ml,mh⟩)
  have hθ := cubic_lt lo (b.parameters hT).2.1 mh
  exact h.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
    (by linarith) (by linarith)) (by positivity))

/-- The other cases in §7: dual exponent pair, Wang, high exponent
pair, standard lengths and the three sampled moments. -/
def OtherBranches : Prop :=
  ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, ∀ hT : 4 ≤ T,
    ∀ (f : ShortShift.Bridge.Phase) (d : ShortShift.Bridge.Block) (hd : d.valid T θ),
      let b := Prefix.block f d (by linarith) hd
      Remaining b.p b.m →
      ¬ Dual.middleRange b.p b.m → ¬ cubicRange b.p b.m →
      ∀ a, Branch b.p b.m a → a ≤ θ → b.S ≤ C * T^(a+η)

theorem retained_of_sources
    (transform : Dual.MiddleTransform)
    (levels : Dual.LocalizedLevels)
    (pairs : Dual.ArithmeticPairs)
    (cubic : CubicReduction)
    (rest : OtherBranches) : Prefix.RetainedEstimate θ := by
  intro ε hε
  obtain ⟨B,hB,hmiddle⟩ := Dual.middle_of_sources levels pairs transform ε hε
  obtain ⟨C,hC,hcubic⟩ := cubic_of_reduction cubic ε hε
  obtain ⟨D,hD,hrest⟩ := rest ε hε
  let E := 100000000000+B+C+D
  have he : 0 < E := by unfold E; positivity
  refine ⟨E,he,?_⟩
  intro T hT f d hd
  have ht : 1 ≤ T := by linarith
  have ht' : 0 < T := by linarith
  let b := Prefix.block f d (by linarith : 0 ≤ T) hd
  rw [Prefix.prefix_eq f d (by linarith) hd]
  change b.S ≤ E * T^(θ+ε)
  have lift {K a : ℝ} (hk : K ≤ E) (ha : a ≤ θ+ε) (hs : b.S ≤ K*T^a) :
      b.S ≤ E*T^(θ+ε) :=
    hs.trans (mul_le_mul hk (Real.rpow_le_rpow_of_exponent_le ht ha) (by positivity) he.le)
  by_cases hr : Remaining b.p b.m
  · by_cases hm : Dual.middleRange b.p b.m
    · exact lift (by unfold E; linarith) le_rfl (hmiddle T hT b d.H rfl hm)
    by_cases hc : cubicRange b.p b.m
    · exact lift (by unfold E; linarith) le_rfl (hcubic T hT b hc)
    obtain ⟨m,p,h⟩ := b.parameters hT
    obtain ⟨a,ha,hθ⟩ := coverage m p h
    exact lift (by unfold E; linarith) (add_le_add_left hθ ε)
      (hrest T hT f d hd hr hm hc a ha hθ)
  · exact lift (by unfold E; linarith) (by linarith) (outside_remaining b hT hr)

/-- Conditional Theorem 1 using the lower-level analytic inputs. -/
theorem radius_of_sources
    (transform : Dual.MiddleTransform)
    (levels : Dual.LocalizedLevels)
    (pairs : Dual.ArithmeticPairs)
    (cubic : CubicReduction)
    (rest : OtherBranches) : RadiusBound :=
  squared_iff_radius.mp (Prefix.disk_of_retained (by norm_num [θ])
    (retained_of_sources transform levels pairs cubic rest))

end GaussCircle
