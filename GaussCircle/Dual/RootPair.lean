module

public import GaussCircle.Dual.Transform
public import GaussCircle.Dual.DyadPair

/-! The two exponent pairs used on opposite sides of the transition.
The inputs use the derivative comparison in the two cited works.
The extra loss on both powers contributes at most T^ε since MU = T^p. -/
set_option maxHeartbeats 900000
@[expose] public noncomputable section
namespace GaussCircle.Dual
open Finset

/-- Specialization to the shifted square-root phases on a bounded
number of dyads. X is the product of T and one harmonic index. -/
def RootPair (κ ℓ : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ A : ℝ, 0 < A ∧ ∀ M U X ω : ℝ,
    1 ≤ M → 1 ≤ U → U ≤ M^2 → M^2*U ≤ X → X ≤ 2*(M^2*U) → |ω| ≤ 1/4 →
    ∀ l u : ℕ, Ico l u ⊆ band U →
      ‖∑ q ∈ Ico l u, e (Real.sqrt (X*q)-ω*q)‖ ≤ A*M^(κ+η)*U^(ℓ+η)

theorem root_of_exponent {κ ℓ : ℝ} (ep : ExponentPair κ ℓ) (hk : 0 ≤ κ) (hl : 0 ≤ ℓ) :
    RootPair κ ℓ := fun _ he => dyad_pair ep hk hl he

/-- The power after multiplication by M/√ρ. -/
def pairExponent (κ ℓ p m : ℝ) := m-p/2 + m*κ + (p-m)*ℓ

theorem rows_of_pair {κ ℓ ε : ℝ} (est : RootPair κ ℓ) (he : 0 < ε) :
    ∃ A : ℝ, 0 < A ∧ ∀ {T : ℝ} (b : Block T) {H : ℕ}, 4 ≤ T → b.H = H →
      pairExponent κ ℓ b.p b.m ≤ θ → RowBound b H (A*T^(θ+ε)) := by
  obtain ⟨A,ha,hs⟩ := est ε he
  refine ⟨A,ha,?_⟩
  intro T b H hT hh hp ω hω l u a hw hi
  have ht : 0 < T := by linarith
  have ht' : 1 ≤ T := by linarith
  have hH : 0 < b.H := by linarith [b.Hge]
  obtain ⟨hm,hu,hl⟩ := b.parameters hT
  unfold h at hl
  let U := T^(b.p-b.m)
  have hU : 1 ≤ U := Real.one_le_rpow ht' (by linarith)
  have hM := SmallH.M_ge b hT
  have hle : U ≤ b.M^2 := by
    rw [SmallH.M_eq b hT,← Real.rpow_mul_natCast ht.le]
    apply Real.rpow_le_rpow_of_exponent_le ht'
    push_cast
    linarith
  have hX : b.M^2*U = T*H := by
    unfold U
    rw [← hh,mul_comm T,SmallH.HT_eq b hT,SmallH.M_eq b hT,
      ← Real.rpow_mul_natCast ht.le,← Real.rpow_add ht]
    congr 1
    push_cast
    ring
  have hrow (i : ℕ) (h : i ∈ Ico H (2*H)) :
      ‖a i * ∑ q ∈ Ico (l i) (u i), row T ω i q‖ ≤ A*b.M^(κ+ε)*U^(ℓ+ε) := by
    have lo : (H:ℝ) ≤ i := by exact_mod_cast (mem_Ico.mp h).1
    have hi' : (i:ℝ) ≤ 2*H := by exact_mod_cast (mem_Ico.mp h).2.le
    have h₁ := mul_le_mul_of_nonneg_left lo ht.le
    have h₂ := mul_le_mul_of_nonneg_left hi' ht.le
    rw [norm_mul]
    apply (mul_le_of_le_one_left (norm_nonneg _) (hw i)).trans
    simp only [row,osc_eq_e]
    exact hs _ _ _ ω hM hU hle (by rwa [hX]) (by rw [hX]; linarith) hω _ _ (hi i h)
  have hr := norm_sum_le_of_le _ hrow
  rw [sum_const,nsmul_eq_mul,Nat.card_Ico,show 2*H-H = H by omega,← hh] at hr
  rw [prefactor b hT]
  apply (mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ T^(b.m-b.p/2)/b.H)).trans
  calc
    _ = A*T^(b.m-b.p/2 + b.m*(κ+ε) + (b.p-b.m)*(ℓ+ε)) := by
      unfold U
      rw [SmallH.M_eq b hT,← Real.rpow_mul ht.le,← Real.rpow_mul ht.le,
        Real.rpow_add ht,Real.rpow_add ht]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ht'
      (by unfold pairExponent at hp; nlinarith)) ha.le

theorem block_of_pair {κ ℓ : ℝ} (est : RootPair κ ℓ) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ {T : ℝ} (b : Block T) {H : ℕ}, 4 ≤ T →
      b.H = H → b.p-b.m ≤ θ → pairExponent κ ℓ b.p b.m ≤ θ →
      b.S ≤ C*T^(θ+ε) := by
  intro ε hε
  obtain ⟨A,ha,H⟩ := rows_of_pair est hε
  exact ⟨52428800000+1568*A,by positivity,fun b _ ht hh hn hp =>
    block_of_rows b ht hh hn hε.le (H b ht hh hp)⟩

/-- The [HB, Theorem 2] choice k = 6 on page 24. -/
theorem low_pair {p m : ℝ} (hp : p ≤ 0.6255) (hm : m ≤ 1/2) :
    pairExponent (1/100) (14/15) p m ≤ θ := by
  unfold pairExponent θ
  linarith

/-- The [TY, Lemma 1.1] choice before the B process on page 27. -/
theorem high_pair {p m : ℝ} (hp : p ≤ 29/42) (hm : m ≤ 0.4) :
    pairExponent (18/199) (593/796) p m ≤ θ := by
  unfold pairExponent θ
  linarith

end GaussCircle.Dual
