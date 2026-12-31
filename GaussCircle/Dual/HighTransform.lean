module

public import GaussCircle.Dual.HighRow
public import GaussCircle.Dual.HighSubstitution
public import GaussCircle.Dual.HighTail

/-! Unconditional transformation of one ninth-root row at the precision
of [C, (4.14)]. The constant in the interior estimate is uniform on the
whole family of normalized saddles. -/
@[expose] public noncomputable section
namespace GaussCircle.Dual.Pair.High

theorem row_transform : RowTransform := by
  obtain ⟨B,bp,ctrl⟩ := Shape.controls
  have bpos := zero_lt_one.trans_le bp
  apply row_of_interior (B:=4*10^9*B+300*B^2) (by positivity)
  intro T ρ U r H q i g p hp v hv n h
  obtain ⟨X,s,a,b,j⟩ := g.interior hp hv h
  rw [j.error_eq]
  exact j.estimate (ctrl s j.sp j.su) _

end GaussCircle.Dual.Pair.High
