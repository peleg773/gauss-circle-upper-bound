module

public import GaussCircle.Dual.SieveGridRound
public import GaussCircle.Dual.GridSieve

/-! The scalar double large sieve of [C, p. 15]. Round both sets to
a common Fourier grid, retaining multiplicities. The two bounded
correction factors in Mesh.transfer restore the exact real phase. -/
set_option maxHeartbeats 1000000
@[expose] public noncomputable section
namespace GaussCircle.Dual.Pair
open Real Finset CommonPrime

def scalarCost (D E : ℝ) := Real.exp (2*π)^2 * √(16*(D+1)*(E+1)+1)

theorem scalar_sieve {α β : Type*} (S : Finset α) (I : Finset β)
    (x : α → ℝ) (y : β → ℝ) {D E X : ℝ} (dp : 0 < D) (ep : 0 < E) (xp : 1 ≤ X)
    (hx : ∀ i ∈ S, |x i| ≤ D) (hy : ∀ j ∈ I, |y j| ≤ E) :
    BilinearEstimate S I (fun i j => X*x i*y j)
      (scalarCost D E*√X*√(collisionCount S x X)*√(collisionCount I y X)) := by
  obtain ⟨m,A,B,s⟩ := exists_mesh dp ep xp
  have pos := zero_lt_one.trans_le xp
  let p := fun i => ⌊A*x i⌋
  let q := fun j => ⌊B*y j⌋
  have hp := mesh_range x (pos.trans_le s.fineA) s.rangeA hx
  have hq := mesh_range y (pos.trans_le s.fineB) s.rangeB hy
  let W := √((16*(D+1)*(E+1)+1)*X)*√(collisionCount S x X)*√(collisionCount I y X)
  have est : BilinearEstimate S I (fun i j => (p i:ℝ)*q j/m) W := by
    intro a b ha hb
    apply (grid_sieve S I m s.mp p q hp hq a b ha hb).trans
    have cx := mesh_collisions S x pos s.fineA
    have cy := mesh_collisions I y pos s.fineB
    unfold W p q
    have := s.size
    gcongr
  intro a b ha hb
  apply (s.transfer x y hx hy est a b ha hb).trans_eq
  unfold W scalarCost
  rw [sqrt_mul (by positivity)]
  ring

end GaussCircle.Dual.Pair
