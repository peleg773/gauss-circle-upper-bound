module

public import GaussCircle.Disk
public import GaussCircle.Recovery.DiskReturn

/-! The natural-number dyads used by the Fourier proof are special cases
of the real parameters and integer sites in (1). -/
@[expose] public noncomputable section
namespace GaussCircle.Prefix

theorem discrepancy_eq (T : ℝ) : ShortShift.discrepancy T = error T := rfl

def phase : ShortShift.Bridge.Phase → Phase
  | .denominatorPlus => .denomPlus
  | .denominatorMinus => .denomMinus
  | .translatedPlus => .shiftPlus
  | .translatedMinus => .shiftMinus

theorem phase_eval (f : ShortShift.Bridge.Phase) (T : ℝ) (n : ℕ) :
    (phase f).eval T n = f.value T n := by cases f <;> rfl

variable {T : ℝ} (f : ShortShift.Bridge.Phase) (b : ShortShift.Bridge.Block)
  (hb : b.valid T θ)

def block (hT : 0 ≤ T) (hb : b.valid T θ) : Block T where
  M := b.M
  H := b.H
  stop := b.stop
  interval := Set.Icc (b.a : ℝ) b.b
  phase := phase f
  Mpos := by exact_mod_cast (show 0 < b.M from hb.1)
  Mle := hb.2.1
  Hge := by exact_mod_cast hb.2.2.2.1
  Hle := by
    apply le_trans _ (Nat.floor_le (by positivity))
    exact_mod_cast hb.2.2.2.2.1
  prefix_lo := by exact_mod_cast hb.2.2.2.2.2.1
  prefix_hi := by exact_mod_cast hb.2.2.2.2.2.2.1
  connected := Set.ordConnected_Icc
  inside := Set.Icc_subset_Icc (by exact_mod_cast hb.2.2.2.2.2.2.2.2.1)
    (by exact_mod_cast hb.2.2.2.2.2.2.2.2.2)

theorem prefix_eq (hT : 0 ≤ T) (hb : b.valid T θ) :
    ShortShift.Bridge.prefixNorm f T b = (block f b hT hb).S := by
  unfold ShortShift.Bridge.prefixNorm Block.S
  rw [one_div, mul_comm (block f b hT hb).H⁻¹, ← div_eq_mul_inv]
  apply congrArg (fun z : ℂ => ‖z‖ / (b.H : ℝ))
  refine Finset.sum_bij (fun j _ => (j : ℤ)) ?_ ?_ ?_ ?_
  · intro j hj
    rw [Block.mem_harmonics]
    change (b.H : ℝ) ≤ ((j : ℤ) : ℝ) ∧ ((j : ℤ) : ℝ) < b.stop
    exact_mod_cast Finset.mem_Ico.mp hj
  · intro i _ j _ hij
    exact_mod_cast hij
  · intro j hj
    rw [Block.mem_harmonics] at hj
    change (b.H : ℝ) ≤ (j : ℝ) ∧ (j : ℝ) < b.stop at hj
    have hj' : (b.H : ℤ) ≤ j ∧ j < (b.stop : ℤ) := by exact_mod_cast hj
    exact ⟨j.toNat, Finset.mem_Ico.mpr (by omega), by omega⟩
  intro j _
  refine Finset.sum_bij (fun n _ => (n : ℤ)) ?_ ?_ ?_ ?_
  · intro n hn
    rw [Block.mem_indices]
    change (b.a : ℝ) ≤ ((n : ℤ) : ℝ) ∧ ((n : ℤ) : ℝ) ≤ b.b
    exact_mod_cast Finset.mem_Icc.mp hn
  · intro n _ m _ hnm
    exact_mod_cast hnm
  · intro n hn
    rw [Block.mem_indices] at hn
    change (b.a : ℝ) ≤ (n : ℝ) ∧ (n : ℝ) ≤ b.b at hn
    have hn' : (b.a : ℤ) ≤ n ∧ n ≤ (b.b : ℤ) := by exact_mod_cast hn
    exact ⟨n.toNat, Finset.mem_Icc.mpr (by omega), by omega⟩
  intro n _
  simp only [block, Int.cast_natCast, phase_eval, e]
  congr 1
  push_cast
  ring

end GaussCircle.Prefix
