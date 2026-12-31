module

public import GaussCircle.Coverage
public import GaussCircle.SmallHSecond

/-! Standard dissection lengths in §7.3. Keep track of all three
choices and the six power margins for the spacing hypotheses on p. 29.
The estimate (5.4) of [C] in this range is an explicit input. -/
set_option maxHeartbeats 1200000
@[expose] public noncomputable section
namespace GaussCircle.Standard
open Real

def first (p m : ℝ) := m + (5-22*p)/35
def second (p m : ℝ) := first p m + 3*z p m/35
def third (p m : ℝ) := first p m + (8*p-5)/35 - z p m/15
def length (p m : ℝ) :=
  if z p m ≤ 0 then first p m else min (second p m) (third p m)

theorem order (p m : ℝ) : second p m ≤ third p m ↔ z p m ≤ edge p := by
  unfold second third edge
  constructor <;> intro h <;> linarith

/-- The six ratios H/R², H/N, R/H, N/M, HN³T/M⁴, H²N³/(MR⁴)
are bounded by negative powers. -/
def Admissible (p m a : ℝ) : Prop :=
  let r := (3*m-a-1)/2
  1/10 < a ∧ 0 < r ∧ h p m - 2*r < -0.003 ∧ h p m - a < -0.003 ∧
    r - h p m < -0.003 ∧ a - m < -0.003 ∧ h p m + 3*a + 1 - 4*m < -0.003 ∧
    2*h p m + 3*a - m - 4*r < -0.003

theorem admissible {p m : ℝ} (lo : 9/14 ≤ p) (hi : p ≤ 29/42)
    (ml : 0.4 ≤ m) (mh : m ≤ 1/2) (hh : 1/12 ≤ h p m) :
    Admissible p m (length p m) := by
  have cases : length p m = first p m ∧ z p m ≤ 0 ∨
      length p m = second p m ∧ 0 < z p m ∧ z p m ≤ edge p ∨
      length p m = third p m ∧ edge p ≤ z p m := by
    unfold length
    split
    · exact .inl ⟨rfl,by assumption⟩
    · rcases le_total (second p m) (third p m) with h | h
      · exact .inr (.inl ⟨min_eq_left h, by linarith, (order p m).mp h⟩)
      · exact .inr (.inr ⟨min_eq_right h, by unfold edge; unfold third second at h; linarith⟩)
  unfold h at hh
  rcases cases with ⟨he,hz⟩ | ⟨he,hz,hz'⟩ | ⟨he,hz⟩ <;>
    rw [he] <;> simp only [Admissible,first,second,third,edge,z,h] at * <;>
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith

def primary (p m a : ℝ) := m - (h p m+a)/2 +
  (h p m-(3*m-a-1)/2)*(2/9)
def companion (p m a : ℝ) := m - 3*a/4 - h p m/4 + (h p m-(3*m-a-1)/2)*(1/3)

theorem identity (p m a : ℝ) : companion p m a = (3*primary p m a-(1-p))/2 := by
  unfold primary companion h
  ring

theorem fits {p m : ℝ} (lo : 9/14 ≤ p) (hi : p ≤ 29/42) (ml : m₀ p ≤ m)
    (use : edge p ≤ z p m ∨ 5/7 ≤ p + max (z p m) 0) :
    primary p m (length p m) ≤ θ ∧ companion p m (length p m) ≤ θ := by
  have hp : primary p m (length p m) ≤ θ := by
    have hedge : 0 < edge p := by unfold edge; linarith
    unfold m₀ θ at ml
    unfold length
    split
    · rename_i hz
      rw [max_eq_right hz] at use
      unfold primary first h θ
      rcases use with h | h <;> linarith
    · rename_i hz
      rw [max_eq_left (le_of_not_ge hz)] at use
      rcases le_total (third p m) (second p m) with he | he
      · rw [min_eq_right he]
        unfold primary third first h z θ
        linarith
      · rw [min_eq_left he]
        have hle := (order p m).mp he
        unfold primary second first h θ
        unfold edge z at *
        rcases use with h | h <;> linarith
  rw [identity]
  exact ⟨hp, by unfold θ at *; linarith⟩

end GaussCircle.Standard
