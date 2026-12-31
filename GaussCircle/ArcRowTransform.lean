module

public import GaussCircle.ArcRowSum
public import GaussCircle.Arc

/-! Restore the horizontal period after the third transformation.
Both the perturbed saddle and the response depend on h/ℓ-v, so the
change of period merely reindexes integer frequencies. -/
set_option maxHeartbeats 1500000
@[expose] public noncomputable section
namespace GaussCircle.Arc.Third
open Real Finset VanDerCorput

variable {ℓ u v ω a b : ℝ}

theorem dual_period (α u v ω a b : ℝ) (hp : 0 < ℓ) (n : ℤ) :
    dual ℓ α u (v-n/ℓ) ω a b = dual ℓ α u v ω a b := by
  have eq (x : ℝ) : slope ℓ u (v-n/ℓ) ω x = slope ℓ u v ω x - n := by
    unfold slope
    field_simp
    ring
  unfold dual
  apply sum_equiv (Equiv.addRight n)
  · intro q
    simp only [mem_Icc,Int.ceil_le,Int.le_floor,Equiv.coe_addRight,Int.cast_add,eq]
    constructor <;> intro h <;> constructor <;> linarith only [h.1,h.2]
  · intro q _
    have h : ((q+n:ℤ):ℝ)/ℓ-v = (q:ℝ)/ℓ-(v-n/ℓ) := by push_cast; ring
    simp only [Equiv.coe_addRight,response,h]

theorem transform (α v : ℝ) {i j : ℤ} {B : ℝ} (ctrl : Quadratic.Controls B)
    (hp : 0 < ℓ) (up : 0 < u) (hi : 1 ≤ (i:ℝ)) (hij : i ≤ j) (hj : (j:ℝ) ≤ 2*i)
    (hs : |ω| ≤ (i:ℝ)/128) :
    ‖(∑ k ∈ Icc i j, e (thirdPhase ℓ α u (-v) ω k)) - dual ℓ α u v ω i j‖ ≤
      errorBound B ℓ u i := by
  let n := ⌊ℓ*v⌋
  have eq : ℓ*(v-n/ℓ) = ℓ*v-n := by field_simp
  have g : Data ℓ u (v-n/ℓ) ω i j :=
    ⟨hp,up,hi,by exact_mod_cast hij,hj,hs,
      by rw [eq]; exact sub_nonneg.mpr (Int.floor_le _),
      by rw [eq]; unfold n; linarith only [Int.sub_one_lt_floor (ℓ*v)]⟩
  have he (k : ℤ) : e (thirdPhase ℓ α u (-v) ω k) =
      e (thirdPhase ℓ α u (-(v-n/ℓ)) ω k) := by
    have hh : thirdPhase ℓ α u (-v) ω k =
        thirdPhase ℓ α u (-(v-n/ℓ)) ω k + ((n*k:ℤ):ℝ) := by
      unfold thirdPhase
      push_cast
      field_simp
      ring
    rw [hh,e_add,e_int,mul_one]
  simp_rw [he]
  rw [← dual_period α u v ω i j hp n]
  exact g.integer_row α ctrl

/-- The summand with all coefficients equal to one at the physical
point (v,α,2√u,ω√u) on p. 23. -/
def physical (v α u ω : ℝ) : Point := ![v, α, 2*√u, ω*√u]

theorem physical_phase (k l : ℤ) (v α u ω : ℝ) :
    (∑ i, physical v α u ω i * frequency (k,l) i) =
      thirdPhase l α u (-v) ω k := by
  simp [Fin.sum_univ_succ,physical,frequency,thirdPhase]
  ring

end GaussCircle.Arc.Third
