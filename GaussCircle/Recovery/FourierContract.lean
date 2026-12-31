/-
Adapted from Marcin Bartosiak's gauss-circle-23-74 (Apache-2.0).
Modified for this project (module paths and Lean version). See PROVENANCE.md.
-/
module

public import GaussCircle.Recovery.DiskPhases
public import GaussCircle.Recovery.HarmonicDyads

set_option maxHeartbeats 2000000
@[expose] public section

noncomputable section
namespace ShortShift.Revision04.FourierContract
open Finset ShortShift.Bridge SharpFourier HarmonicDyads

private def shifted (f : Phase) (T : ℝ) (N : ℕ) :=
  ∑ j ∈ range N, saw (f.value T (j+1))

private theorem oscillation_phases (T : ℝ) (r : ℕ) (hr : 1 ≤ r) :
    DiskPhases.oscillation T r = -saw T - shifted .denominatorPlus T ((r+3)/4-1) +
      shifted .denominatorMinus T ((r+1)/4) + shifted .translatedPlus T r -
      shifted .translatedMinus T r := by
  have hd : (r+3)/4 = (r+3)/4-1+1 := by omega
  dsimp only [DiskPhases.oscillation, shifted]
  conv_lhs => arg 1; arg 1; arg 1; rw [hd, sum_range_succ']
  simp only [Phase.value, sum_sub_distrib, Nat.cast_add_one, Nat.cast_mul, Nat.mul_zero, zero_add]
  have hm (j : ℕ) : ((4*(j+1)-1 : ℕ):ℝ) = 4*((j:ℝ)+1)-1 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  simp_rw [hm]
  have ht (j : ℕ) : T/((j:ℝ)+1)/4 = T/(4*((j:ℝ)+1)) := by rw [div_div, mul_comm]
  simp_rw [ht]
  ring_nf

/-- Every closed disk obeys Fourier recovery for T ≥ 1 on the
universal pointwise Vaaler polynomial input alone. -/
theorem fourier_recovery {θ : ℝ} (hθ : 0 ≤ θ) (V : SubpowerMajorants) : FourierRecovery θ := by
  intro δ hδ
  obtain ⟨C,hC,phase⟩ := phase_prefix V δ hδ
  refine ⟨11+16*C, by positivity, ?_⟩
  intro T hT B hB bound
  have hT₀ := zero_le_one.trans hT
  let r := Nat.sqrt ⌊T⌋₊
  have hfloor : 1 ≤ ⌊T⌋₊ := (Nat.one_le_floor_iff _).2 hT
  have hr : 1 ≤ r := by
    dsimp [r]
    exact Nat.le_sqrt.mpr (by simpa using hfloor)
  have hs : (r:ℝ) ≤ Real.sqrt T := by
    apply (Real.le_sqrt (Nat.cast_nonneg _) hT₀).2
    calc
      _ ≤ (⌊T⌋₊:ℝ) := by exact_mod_cast (show r^2 ≤ ⌊T⌋₊ by simpa [r,pow_two] using Nat.sqrt_le ⌊T⌋₊)
      _ ≤ _ := Nat.floor_le hT₀
  let A := T^δ*(T^θ+B)
  have hA : 1 ≤ A := by
    apply one_le_mul_of_one_le_of_one_le
    · exact Real.one_le_rpow hT hδ.le
    · linarith [Real.one_le_rpow hT hθ]
  have hsum (f : Phase) (N : ℕ) (hn : N ≤ r) : |shifted f T N| ≤ C*A := by
    have h := phase f θ T B N hT hθ hB ((by exact_mod_cast hn : (N:ℝ) ≤ r).trans hs) (bound f)
    rw [sum_Ico_eq_sum_range] at h
    simpa [shifted,A,Nat.add_comm, mul_assoc] using h
  have hp := hsum .denominatorPlus ((r+3)/4-1) (by omega)
  have hm := hsum .denominatorMinus ((r+1)/4) (by omega)
  have ht := hsum .translatedPlus r le_rfl
  have hu := hsum .translatedMinus r le_rfl
  have hsaw : |saw T| ≤ 1/2 := by
    rw [saw, abs_le]
    constructor <;> linarith [Int.floor_le T, Int.lt_floor_add_one T]
  have hdisc := DiskPhases.sharp_four_phases T hT₀
  change |ShortShift.discrepancy T - 4*DiskPhases.oscillation T r| ≤ 9 at hdisc
  rw [oscillation_phases T r hr, abs_le] at hdisc
  rw [abs_le] at hp hm ht hu hsaw ⊢
  change -( (11+16*C)*T^δ*(T^θ+B)) ≤ _ ∧ _ ≤ _
  have he : (11+16*C)*T^δ*(T^θ+B) = 11*A+16*(C*A) := by dsimp [A]; ring
  rw [he]
  constructor <;> linarith

end ShortShift.Revision04.FourierContract
