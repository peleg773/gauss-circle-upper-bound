module

public import GaussCircle.Sampling
public import GaussCircle.Dual.Power

/-! The five factors of (42), with separate bounds for the number
of arcs and their four-coordinate pair count. Here t = T^k. -/
set_option maxHeartbeats 1000000
@[expose] public noncomputable section
namespace GaussCircle.Sampling
open GaussCircle.Dual

def front (p m u : ℝ) := (n p m u - h p m)/2
def volumePower (p m u k : ℝ) := 4*h p m + 2*n p m u - 6*rExp p m u + 2*k
def arcPower (p m u k : ℝ) := m - n p m u - 2*k

/-- [H, (II.6.3)] for z ≤ 0 and [H, (II.6.4)] for z > 0. -/
def pairPower (p m u k : ℝ) :=
  if u = 0 then m - n p m u + 2*k
  else 2*m + 4*rExp p m u - 2*h p m - 4*n p m u +
    (2/3)*(k + rExp p m u - h p m) + max (7*gap p u/3 - 2*k/3) 0

theorem combine (q p m u k : ℝ) (hq : 8 ≤ q) :
    front p m u + volumePower p m u k*(1/q) + arcPower p m u k*(1-2/q) +
      pairPower p m u k*(1/q) + k = sample q p m u k := by
  have : 0 < q := by linarith
  unfold front volumePower arcPower pairPower sample transform rExp n h w
  split
  · subst u
    field_simp
    ring
  · field_simp
    ring

/-- The normalized contribution before summing over denominator blocks.
The five bases are the prefactor, sampling volume, arc count, pair
count and normalized prefix norm. -/
def term (q a v i b d : ℝ) := a * v^(1/q) * i^(1-2/q) * b^(1/q) * d

variable {T q C η p m u k a V N B D loss : ℝ}

theorem size_power {r f s : ℝ} (ha : Size T f C s) (ht : 0 < T) (hc : 1 ≤ C)
    (hr : 0 ≤ r) (hr' : r ≤ 1) : Size T (f^r) C (s*r) := by
  have h := ha.pow ht hr
  exact ⟨h.nonneg,ha.pos,h.le.trans
    (mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le hc hr') (by positivity))⟩

theorem contribution (ht : 1 ≤ T) (hq : 8 ≤ q) (hk : 0 ≤ k)
    (hc : 1 ≤ C) (he : 0 < η)
    (ha : Size T a C (front p m u + η))
    (hv : Size T V C (volumePower p m u k + η))
    (hn : Size T N C (arcPower p m u k + η))
    (hb : Size T B C (pairPower p m u k + η))
    (hd : Size T D C (k+loss+η))
    (hθ : sample q p m u 0 + loss ≤ θ) :
    term q a V N B D ≤ C^5 * T^(θ+5*η) := by
  have ht' : 0 < T := by linarith
  have hq' : 0 < q := by linarith
  have r : 1/q ≤ 1 := (div_le_iff₀ hq').mpr (by linarith)
  have s : 2/q ≤ 1 := (div_le_iff₀ hq').mpr (by linarith)
  have t : 1-2/q ≤ 1 := sub_le_self _ (by positivity)
  have h₁ := size_power hv ht' hc (by positivity) r
  have h₂ := size_power hn ht' hc (sub_nonneg.mpr s) t
  have h₃ := size_power hb ht' hc (by positivity) r
  have h₄ := ((((ha.mul h₁ ht').mul h₂ ht').mul h₃ ht').mul hd ht')
  rw [show C^5 = C*C*C*C*C by ring]
  have hs := sample_decreases (p := p) (m := m) (u := u) hq hk
  have hr := mul_le_mul_of_nonneg_left r he.le
  have ht₂ := mul_le_mul_of_nonneg_left t he.le
  refine (h₄.weaken ht ?_).le
  linarith only [combine q p m u k hq,hs,hθ,hr,ht₂]

end GaussCircle.Sampling
