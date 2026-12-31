module

public import GaussCircle.Standard

/-! Converting (5.4) at the three standard lengths into the target
estimate when the first term gives sufficient cancellation. -/
@[expose] public noncomputable section
namespace GaussCircle.Standard
open Real

def rhs (M H N W : ℝ) :=
  M / √(H*N) * W^(2/9:ℝ) + M / (N^(3/4:ℝ)*H^(1/4:ℝ)) * W^(1/3:ℝ)

def atLength (T p m a : ℝ) :=
  rhs (T^m) (T^(h p m)) (T^a) (T^(h p m-(3*m-a-1)/2))

theorem evaluate {T : ℝ} (ht : 0 < T) (p m a : ℝ) :
    atLength T p m a = T^(primary p m a) + T^(companion p m a) := by
  unfold atLength rhs
  rw [Real.sqrt_eq_rpow]
  simp only [← Real.rpow_mul ht.le,← Real.rpow_add ht,← Real.rpow_sub ht]
  unfold primary companion
  congr 2 <;> ring

/-- [C, (5.4)] at the standard lengths with bounded rounding factors
absorbed in the uniform constant. Restricted to the blocks of §7.3
where this inequality is used. -/
def Estimate : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ A : ℝ, 0 < A ∧ ∀ T : ℝ, 4 ≤ T →
    ∀ (b : Block T) (H : ℕ), b.H = H → 9/14 ≤ b.p → 1/12 ≤ h b.p b.m →
      0.4 < b.m → m₀ b.p < b.m →
      (edge b.p ≤ z b.p b.m ∨ 5/7 ≤ b.p + max (z b.p b.m) 0) →
      Admissible b.p b.m (length b.p b.m) →
      b.S ≤ A*T^ε * atLength T b.p b.m (length b.p b.m)

theorem bound (est : Estimate) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 4 ≤ T →
      ∀ (b : Block T) (H : ℕ), b.H = H → 9/14 ≤ b.p → 1/12 ≤ h b.p b.m →
        0.4 < b.m → m₀ b.p < b.m →
        (edge b.p ≤ z b.p b.m ∨ 5/7 ≤ b.p + max (z b.p b.m) 0) →
        b.S ≤ C*T^(θ+ε) := by
  intro ε hε
  obtain ⟨A,ha,hs⟩ := est ε hε
  refine ⟨2*A,by positivity,?_⟩
  intro T hT b H hh lo h₀ ml h₁ hu
  obtain ⟨mh,hi,_⟩ := b.parameters hT
  have ht : 1 ≤ T := by linarith
  have ht' : 0 < T := by linarith
  have h := hs T hT b H hh lo h₀ ml h₁ hu (admissible lo hi ml.le mh h₀)
  obtain ⟨h₂,h₃⟩ := fits lo hi h₁.le hu
  rw [evaluate ht'] at h
  refine h.trans ((mul_le_mul_of_nonneg_left (add_le_add
    (Real.rpow_le_rpow_of_exponent_le ht h₂) (Real.rpow_le_rpow_of_exponent_le ht h₃))
    (by positivity : 0 ≤ A*T^ε)).trans_eq ?_)
  rw [Real.rpow_add ht']
  ring

end GaussCircle.Standard
