module

public import GaussCircle.Dual.EighthLabels

/-! Robert–Sargos at exponent −1/8 is equivalent to a single exact
additive energy estimate on an integer sequence. In the forward direction
the tolerance is fixed at 3/A². In the reverse direction every positive
tolerance is allowed, including those much smaller than A⁻². -/
set_option maxHeartbeats 1400000
@[expose] public noncomputable section
namespace GaussCircle.Dual.Pair.Eighth
open Finset Real

def EnergyBound : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 4 ≤ N →
    (energy N:ℝ) ≤ C*(N:ℝ)^(2+ε)

variable {N : ℕ} {A δ : ℝ}

theorem coarse (ha : 2 ≤ A) (dp : 0 < δ) :
    ((reciprocalEighthQuads A δ).card:ℝ) ≤ 2*(2*(8*δ*A^2+2)+1)*energy ⌊2*A⌋₊ := by
  let N := ⌊2*A⌋₊
  have ap : 0 < A := by linarith
  have hi : (N:ℝ) ≤ 2*A := Nat.floor_le (by positivity)
  have rn : 0 ≤ resolution N := by unfold resolution; positivity
  have sub : reciprocalEighthQuads A δ ⊆
      closeOrdinatePairs (pairs N) (fun x => pairLabel N x) (8*δ*A^2+2) := by
    intro w hw
    obtain ⟨m,h⟩ := mem_filter.mp hw
    have mem : w ∈ pairs N ×ˢ pairs N := by unfold pairs N; rw [interval_eq A ha]; exact m
    change |pairValue w.1 - pairValue w.2| < δ*A^(-(1/8):ℝ) at h
    have a := pair_round (mem_product.mp mem).1
    have b := pair_round (mem_product.mp mem).2
    have u : |resolution N * (pairValue w.1-pairValue w.2)| ≤ 8*δ*A^2 := by
      rw [abs_mul,abs_of_nonneg rn]
      apply (mul_le_mul_of_nonneg_left h.le rn).trans
      linarith only [mul_le_mul_of_nonneg_left (upper ha hi) dp.le]
    refine mem_filter.mpr ⟨mem,abs_le.mpr ?_⟩
    dsimp only
    constructor <;> linarith only [a.1,a.2,b.1,b.2,(abs_le.mp u).1,(abs_le.mp u).2]
  exact (Nat.cast_le.mpr (card_le_card sub)).trans
    (label_spacing (pairs N) (pairLabel N) (by positivity))

theorem fine (ha : 2 ≤ A) (eq : ⌊2*A⌋₊ = N) :
    energy N ≤ (reciprocalEighthQuads A (3/A^2)).card := by
  have ap : 0 < A := by linarith
  have lo : A ≤ N := by
    rw [← eq]
    linarith only [ha,Nat.lt_floor_add_one (2*A)]
  have np : 0 < (N:ℝ) := ap.trans_le lo
  have rp : 0 < resolution N := by unfold resolution; positivity
  apply card_le_card
  intro w hw
  obtain ⟨mem,e⟩ := mem_filter.mp hw
  have a := pair_round (mem_product.mp mem).1
  have b := pair_round (mem_product.mp mem).2
  rw [e] at a
  refine mem_filter.mpr ⟨?_,?_⟩
  · rw [pairs,← eq,interval_eq A ha] at mem
    exact mem
  change |pairValue w.1-pairValue w.2| < 3/A^2*A^(-(1/8):ℝ)
  apply lt_of_mul_lt_mul_left _ rp.le
  have h : |resolution N * (pairValue w.1-pairValue w.2)| < 2 := by
    rw [abs_lt]
    constructor <;> linarith only [a.1,a.2,b.1,b.2]
  rw [abs_mul,abs_of_pos rp] at h
  apply h.trans_le
  have q := mul_le_mul_of_nonneg_left (lower ha lo) (by positivity : 0 ≤ 3/A^2)
  rw [div_mul_cancel₀ _ (by positivity)] at q
  linarith only [q]

theorem of_spacing (rs : RobertSargos) : EnergyBound := by
  intro ε ep
  obtain ⟨C,cp,h⟩ := rs ε ep
  refine ⟨4*C,by positivity,?_⟩
  intro N hN
  have n : (4:ℝ) ≤ N := by exact_mod_cast hN
  have np : 0 < (N:ℝ) := by linarith
  let A := (N:ℝ)/2
  have ha : 2 ≤ A := by unfold A; linarith
  have ap : 0 < A := by linarith
  have e : ⌊2*A⌋₊ = N := by rw [show 2*A = N by unfold A; ring,Nat.floor_natCast]
  apply (Nat.cast_le.mpr (fine ha e)).trans
  apply (h A (3/A^2) ha (by positivity)).trans
  rw [show A^2+3/A^2*A^4 = 4*A^2 by field_simp; ring,
    Real.rpow_add np, Real.rpow_two]
  have an : A ≤ N := by unfold A; linarith
  calc
    _ ≤ C*(N:ℝ)^ε*(4*(N:ℝ)^2) := by gcongr
    _ = _ := by ring

theorem to_spacing (src : EnergyBound) : RobertSargos := by
  intro ε ep
  obtain ⟨C,cp,h⟩ := src ε ep
  refine ⟨32*C*2^(2+ε),by positivity,?_⟩
  intro A δ ha dp
  have ap : 0 < A := by linarith
  have n : 4 ≤ ⌊2*A⌋₊ := Nat.le_floor (by push_cast; linarith)
  apply (coarse ha dp).trans
  apply (mul_le_mul_of_nonneg_left (h _ n) (by positivity : 0 ≤ 2*(2*(8*δ*A^2+2)+1))).trans
  have q := Real.rpow_le_rpow (Nat.cast_nonneg (α:=ℝ) ⌊2*A⌋₊)
    (Nat.floor_le (by positivity : 0 ≤ 2*A)) (by positivity : 0 ≤ 2+ε)
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left q cp.le)
    (by positivity : 0 ≤ 2*(2*(8*δ*A^2+2)+1))).trans
  rw [Real.mul_rpow (by norm_num) ap.le,Real.rpow_add ap,Real.rpow_two]
  linarith only [show 0 ≤ C*2^(2+ε)*A^ε*A^2 by positivity]

theorem spacing_iff_energy : RobertSargos ↔ EnergyBound := ⟨of_spacing,to_spacing⟩

end GaussCircle.Dual.Pair.Eighth
