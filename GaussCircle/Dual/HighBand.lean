module

public import GaussCircle.Dual.PairBands
public import GaussCircle.Dual.PairLegendre
public import GaussCircle.Dual.MonomialSpacing

/-! Indices for the transformation on the remaining Fourier bands of [C, §4].
The variable r is the relative frequency displacement, not the disk radius. -/
@[expose] public noncomputable section
namespace GaussCircle.Dual.Pair.High
open Real Finset CommonPrime MonomialSpacing

abbrev Row := ℤ × ℤ
abbrev Site := ℕ × ℕ

def frequencies (q i : ℕ) := (fourierSlice q i).image (fun j => j+1)
def shifts (r V : ℝ) (v : ℕ) :=
  (Icc 1 ⌊10^7*r*V⌋₊).filter fun t : ℕ => r/100 ≤ stationaryRatio v t
def sites (q i : ℕ) (r : ℝ) : Finset Site :=
  let V := (2:ℝ)^i
  ((frequencies q i) ×ˢ (Icc 1 ⌊10^7*r*V⌋₊)).filter fun p => r/100 ≤ stationaryRatio p.1 p.2

def saddle (T : ℝ) (p : Row) (s : Site) :=
  stationaryPoint T p.2 p.1 s.1 s.2

def term (T : ℝ) (H : ℕ) (p : Row) (s : Site) : ℂ :=
  let h := saddle T p s
  if (H:ℝ) ≤ h ∧ h < 2*H then
    ((√(s.1 * curvature T p.2 p.1 h))⁻¹ : ℝ) *
      osc (s.1 * predictedShift T p.2 p.1 h - s.2*h)
  else 0

def original (T : ℝ) (H : ℕ) (p : Row) (v : ℕ) :=
  ∑ h ∈ Ico H (2*H), osc (v*predictedShift T p.2 p.1 h)

def mainSum (T z K r : ℝ) (H q i : ℕ) (b : ℕ → ℂ) :=
  ∑ p ∈ rectangle z K, ∑ s ∈ sites q i r, b s.1 * term T H p s

def bandMass (T z K : ℝ) (H q i : ℕ) :=
  ∑ j ∈ fourierSlice q i, column T z K H j

end GaussCircle.Dual.Pair.High
