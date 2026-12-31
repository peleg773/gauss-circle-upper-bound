/-
Adapted from Marcin Bartosiak's gauss-circle-23-74 (Apache-2.0).
Modified for this project (module paths and Lean version). See PROVENANCE.md.
-/
module

public import GaussCircle.Recovery.DiskDivisors
public import GaussCircle.Recovery.SharpFourier
public import GaussCircle.Recovery.CharacterTail
public import Mathlib.Algebra.Order.Floor.Semifield

set_option maxHeartbeats 2000000
@[expose] public section

noncomputable section
namespace ShortShift.Revision04.DiskPhases
open Finset SharpFourier

private theorem partial_sign (r : ℕ) :
    1-2*(charPartial r : ℝ) = (-1:ℝ)^((r+1)/2) := by
  simp only [charPartial_floor, neg_one_pow_eq_ite, Nat.even_iff]
  split
  · exact_mod_cast (by omega : (1:ℤ)-2*((((r:ℤ)+3)/4)-(((r:ℤ)+1)/4)) = 1)
  · exact_mod_cast (by omega : (1:ℤ)-2*((((r:ℤ)+3)/4)-(((r:ℤ)+1)/4)) = -1)

/-- Exact Dirichlet split of the physical closed disk at every real squared radius. -/
theorem closed_two_arms (T : ℝ) (hT : 0 ≤ T) :
    (ShortShift.closedCount T : ℤ) =
      1 + 4*((∑ i ∈ range (Nat.sqrt ⌊T⌋₊), ZMod.χ₄ ((i+1 : ℕ) : ZMod 4) *
        (⌊T⌋₊/(i+1) : ℕ)) +
        ∑ j ∈ range (Nat.sqrt ⌊T⌋₊), (charPartial (⌊T⌋₊/(j+1)) - charPartial (Nat.sqrt ⌊T⌋₊))) := by
  rw [DiskDivisors.closedCount_hyperbola_range T hT, character_hyperbola]

/-- Both arms expressed using the translated right-inclusive sawtooth and the true character.
    Before the odd residue classes of the character are separated, the first arm is one sum. -/
theorem closed_sawtooth (T : ℝ) (hT : 0 ≤ T) :
    (ShortShift.closedCount T : ℝ) =
      1 + 4*((∑ i ∈ range (Nat.sqrt ⌊T⌋₊), (ZMod.χ₄ ((i+1 : ℕ) : ZMod 4) : ℝ) *
          (T/(i+1) - saw (T/(i+1)) - 1/2)) +
        ∑ j ∈ range (Nat.sqrt ⌊T⌋₊),
          (1/2 + saw ((T/(j+1))/4+1/4) - saw ((T/(j+1))/4-1/4) -
            (charPartial (Nat.sqrt ⌊T⌋₊) : ℝ))) := by
  have realSplit := congrArg (fun z : ℤ ↦ (z : ℝ)) (closed_two_arms T hT)
  push_cast at realSplit
  rw [realSplit]
  congr 2
  apply congrArg₂ (·+·)
  · apply sum_congr rfl
    intro i _
    rw [Nat.cast_add_one]
    congr 1
    have hpos : 0 ≤ T/((i+1:ℕ):ℝ) := by positivity
    have hfloor := Int.natCast_floor_eq_floor hpos
    rw [Nat.floor_div_natCast] at hfloor
    have hreal := congrArg (fun z : ℤ ↦ (z : ℝ)) hfloor
    push_cast at hreal
    have peel (x : ℝ) : x - saw x - 1/2 = (⌊x⌋ : ℝ) := by unfold saw; ring
    rw [peel]
    exact hreal
  · apply sum_congr rfl
    intro j _
    have hphase := translated_phases (T/((j+1:ℕ):ℝ)) (by positivity)
    rw [Nat.floor_div_natCast] at hphase
    push_cast at hphase
    rw [hphase]

/-- Quantitative cancellation of the deterministic terms of the two sharp arms.
    The constant is uniform, and also covers the origin. -/
theorem deterministic_bound (T : ℝ) (hT : 0 ≤ T) :
    let r := Nat.sqrt ⌊T⌋₊
    |1-2*(charPartial r:ℝ) + 4*(r:ℝ)*(1/2-(charPartial r:ℝ)) -
      4*T*(Real.pi/4 - ∑ i ∈ range r, (ZMod.χ₄ ((i+1:ℕ) : ZMod 4):ℝ)/(i+1))| ≤ 9 := by
  dsimp only
  let r := Nat.sqrt ⌊T⌋₊
  let k := (r+1)/2
  let n := 2*k
  let d : ℝ := (n:ℝ)+1
  have hr0 : (r:ℝ)^2 ≤ T := by
    have h := Nat.sqrt_le ⌊T⌋₊
    calc
      _ ≤ (⌊T⌋₊ : ℝ) := by exact_mod_cast (by simpa [r,pow_two] using h : r^2 ≤ ⌊T⌋₊)
      _ ≤ T := Nat.floor_le hT
  have hr1 : T ≤ ((r:ℝ)+1)^2 := by
    have hb : ⌊T⌋₊+1 ≤ (r+1)^2 := Nat.lt_succ_sqrt' _
    have hb' : (⌊T⌋₊:ℝ)+1 ≤ ((r:ℝ)+1)^2 := by exact_mod_cast hb
    exact (Nat.lt_floor_add_one T).le.trans hb'
  have dLo : (r:ℝ)+1 ≤ d := by
    dsimp [d,n,k]
    exact_mod_cast (show r+1 ≤ 2*((r+1)/2)+1 by omega)
  have dHi : d ≤ (r:ℝ)+2 := by
    dsimp [d,n,k]
    exact_mod_cast (show 2*((r+1)/2)+1 ≤ r+2 by omega)
  have dp : 0 < d := by dsimp [d]; positivity
  have uLo : (r:ℝ)-2 ≤ T/d := by
    apply (le_div_iff₀ dp).2
    nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) r) (sub_nonneg.mpr dHi)]
  have uHi : T/d ≤ (r:ℝ)+1 := by
    apply (div_le_iff₀ dp).2
    nlinarith [mul_nonneg (show 0 ≤ (r:ℝ)+1 by positivity) (sub_nonneg.mpr dLo)]
  have small : T/(d*(d+1)) ≤ 1 := by
    apply (div_le_iff₀ (by positivity)).2
    nlinarith [mul_self_le_mul_self (show 0 ≤ (r:ℝ)+1 by positivity) dLo]
  have tail := CharacterTail.tail_error n
  rw [show (n:ℝ)+2 = ((n:ℝ)+1)+1 by ring] at tail
  change 0 ≤ CharacterTail.tail n - 1/(2*d) ∧
    CharacterTail.tail n - 1/(2*d) ≤ 1/(d*(d+1)) at tail
  have hrem := mul_le_mul_of_nonneg_left tail.2 hT
  have hn := mul_nonneg hT tail.1
  have normalize : T*(CharacterTail.tail n - 1/(2*d)) =
      T*CharacterTail.tail n - (T/d)/2 := by field_simp
  rw [normalize, show T*(1/(d*(d+1))) = T/(d*(d+1)) by ring] at hrem
  rw [normalize] at hn
  have scalar : |1+2*(r:ℝ)-4*T*CharacterTail.tail n| ≤ 9 := by
    rw [abs_le]
    constructor <;> linarith
  have heq : 1-2*(charPartial r:ℝ) + 4*(r:ℝ)*(1/2-(charPartial r:ℝ)) -
      4*T*(Real.pi/4 - ∑ i ∈ range r, (ZMod.χ₄ ((i+1:ℕ) : ZMod 4):ℝ)/(i+1)) =
      (-1:ℝ)^k*(1+2*(r:ℝ)-4*T*CharacterTail.tail n) := by
    rw [CharacterTail.truncated_character]
    change _ = (-1:ℝ)^((r+1)/2)*(1+2*(r:ℝ)-4*T*CharacterTail.tail (2*((r+1)/2)))
    rw [← partial_sign]
    ring
  rw [heq, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  exact scalar

theorem split_character_residues (r : ℕ) (f : ℕ → ℝ) :
    (∑ i ∈ range r, (ZMod.χ₄ ((i+1:ℕ) : ZMod 4):ℝ)*f (i+1)) =
    (∑ j ∈ range ((r+3)/4), f (4*j+1)) - ∑ j ∈ range ((r+1)/4), f (4*(j+1)-1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [sum_range_succ, ih, ZMod.χ₄_nat_eq_if_mod_four]
    split_ifs with he ho
    · rw [show (r.succ+3)/4 = (r+3)/4 by omega, show (r.succ+1)/4 = (r+1)/4 by omega]
      simp
    · rw [show (r.succ+3)/4 = (r+3)/4+1 by omega, show (r.succ+1)/4 = (r+1)/4 by omega,
        sum_range_succ, show 4*((r+3)/4)+1 = r+1 by omega]
      push_cast
      ring
    · rw [show (r.succ+3)/4 = (r+3)/4 by omega, show (r.succ+1)/4 = (r+1)/4+1 by omega,
        sum_range_succ, show 4*((r+1)/4+1)-1 = r+1 by omega]
      push_cast
      ring

private theorem split_first (T : ℝ) (r : ℕ) :
    (∑ i ∈ range r, (ZMod.χ₄ ((i+1:ℕ) : ZMod 4):ℝ) *
          (T/(i+1) - saw (T/(i+1)) - 1/2)) =
      T*(∑ i ∈ range r, (ZMod.χ₄ ((i+1:ℕ) : ZMod 4):ℝ)/(i+1)) -
      (∑ i ∈ range r, (ZMod.χ₄ ((i+1:ℕ) : ZMod 4):ℝ)*saw (T/(i+1))) -
      (charPartial r:ℝ)/2 := by
  simp only [charPartial, Int.cast_sum, mul_sum, sum_div, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  ring

/-- Sum of the oscillating contributions to the two arms. The character is split
    into the two odd classes before any harmonic normalization. -/
def oscillation (T : ℝ) (r : ℕ) : ℝ :=
  -(∑ j ∈ range ((r+3)/4), saw (T/(4*j+1:ℕ))) +
    (∑ j ∈ range ((r+1)/4), saw (T/(4*(j+1)-1:ℕ))) +
    (∑ j ∈ range r, (saw ((T/(j+1))/4+1/4) - saw ((T/(j+1))/4-1/4)))

theorem sharp_four_phases (T : ℝ) (hT : 0 ≤ T) :
    |ShortShift.discrepancy T - 4*oscillation T (Nat.sqrt ⌊T⌋₊)| ≤ 9 := by
  let r := Nat.sqrt ⌊T⌋₊
  have h := closed_sawtooth T hT
  rw [split_first] at h
  have split := split_character_residues r (fun d ↦ saw (T/d))
  push_cast at split
  push_cast at h
  dsimp only [r] at split
  rw [split] at h
  have hsum : (∑ j ∈ range r, (1/2 + saw ((T/(j+1))/4+1/4) -
        saw ((T/(j+1))/4-1/4) - (charPartial r:ℝ))) =
      (r:ℝ)*(1/2-(charPartial r:ℝ)) +
      ∑ j ∈ range r, (saw ((T/(j+1))/4+1/4) - saw ((T/(j+1))/4-1/4)) := by
    simp [sum_sub_distrib, sum_add_distrib, mul_sub]
    ring
  rw [hsum] at h
  have b := deterministic_bound T hT
  change |(ShortShift.closedCount T : ℝ) - Real.pi*T - 4*oscillation T r| ≤ 9
  rw [h]
  dsimp only [oscillation]
  convert b using 2
  push_cast
  ring

/-- An unconditional explicit bound from the sharp four phases, including all
    real squared radii and the jump at the origin. -/
theorem closed_discrepancy_sqrt (T : ℝ) (hT : 0 ≤ T) :
    |ShortShift.discrepancy T| ≤ 9+6*Real.sqrt T := by
  have half (x : ℝ) : |saw x| ≤ 1/2 := by
    change |Int.fract x - 1/2| ≤ 1/2
    rw [abs_le]
    constructor <;> linarith [Int.fract_nonneg x, Int.fract_lt_one x]
  have summed (n : ℕ) (f : ℕ → ℝ) (C : ℝ) (h : ∀ i, |f i| ≤ C) :
      |∑ i ∈ range n, f i| ≤ (n:ℝ)*C := by
    exact (abs_sum_le_sum_abs ..).trans (by simpa using sum_le_sum (s:=range n) (fun i _ ↦ h i))
  let r := Nat.sqrt ⌊T⌋₊
  have ha := summed ((r+3)/4) (fun j ↦ saw (T/(4*j+1:ℕ))) _ (fun j ↦ half _)
  have hb := summed ((r+1)/4) (fun j ↦ saw (T/(4*(j+1)-1:ℕ))) _ (fun j ↦ half _)
  have hc := summed r (fun j ↦ saw ((T/(j+1))/4+1/4) - saw ((T/(j+1))/4-1/4)) 1
    (fun j ↦ (abs_sub ..).trans (by linarith [half ((T/(j+1))/4+1/4), half ((T/(j+1))/4-1/4)]))
  have hcount : (((r+3)/4:ℕ):ℝ)+((r+1)/4:ℕ) ≤ (r:ℝ) := by
    exact_mod_cast (show (r+3)/4+(r+1)/4 ≤ r by omega)
  have hr : (r:ℝ) ≤ Real.sqrt T := (Real.le_sqrt (Nat.cast_nonneg _) hT).2 (by
    calc
      _ ≤ (⌊T⌋₊:ℝ) := by exact_mod_cast (show r^2 ≤ ⌊T⌋₊ by simpa [r,pow_two] using Nat.sqrt_le ⌊T⌋₊)
      _ ≤ T := Nat.floor_le hT)
  have h := sharp_four_phases T hT
  change |ShortShift.discrepancy T-4*oscillation T r| ≤ 9 at h
  simp only [oscillation] at h
  rw [abs_le] at ha hb hc h ⊢
  constructor <;> linarith

end ShortShift.Revision04.DiskPhases
