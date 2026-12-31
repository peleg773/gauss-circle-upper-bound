module

public import GaussCircle.Sampling
public import GaussCircle.Moment

/-! A certificate that the powers from §7 cover every block.
An inhabitant of Branch records only numeric eligibility. It has no
built-in assertion about the magnitude of an exponential sum. -/
@[expose] public noncomputable section
namespace GaussCircle

def standard (p c : ℝ) := max c ((3*c - (1 - p))/2)

inductive Branch (p m : ℝ) : ℝ → Prop
  | small (a : h p m ≤ 1/12) :
      Branch p m (max (2*(1+h p m)/7) (2*m - h p m - 1))
  | dual (a : 1/12 ≤ h p m) (b : p ≤ 0.6255) :
      Branch p m (max (13*p/30 + 23*m/300) (1/4))
  | wang (a : 1/12 ≤ h p m) (b : 0.6255 ≤ p) (c : p ≤ 9/14)
      (d : m ≤ 0.4946 ∨ p ≤ 0.639) : Branch p m (wangPower p m)
  | sieve (a : 1/12 ≤ h p m) (b : 0.639 ≤ p) (c : p ≤ 9/14)
      (d : 0.4946 ≤ m) (e : SieveRange p m) : Branch p m (sievePower p m)
  | exponentPair (a : 1/12 ≤ h p m) (b : 9/14 ≤ p) (c : m ≤ 0.4) :
      Branch p m ((195*p + 275*m)/796)
  | third (a : 1/12 ≤ h p m) (b : 9/14 ≤ p) (c : 0.4 ≤ m)
      (d : edge p ≤ z p m) : Branch p m (standard p ((14 - 4*p - 7*m)/27))
  | cubicPair (a : 1/12 ≤ h p m) (b : 9/14 ≤ p) (c : 0.4 ≤ m) (d : m ≤ m₀ p) :
      Branch p m (max (p/4) (pairPower p m))
  | firstSecond (a : 1/12 ≤ h p m) (b : 9/14 ≤ p) (c : 0.4 ≤ m)
      (d : z p m ≤ edge p) :
      Branch p m (standard p ((10 - p - max (z p m) 0)/30))
  | q12 {u : ℝ} (a : 1/12 ≤ h p m) (b : 9/14 ≤ p) (c : p ≤ 0.658)
      (d : u = max (z p m) 0) (e : u ≤ edge p) (f : Adjusted p m u)
      (g : 2*w p u < n p m u - rExp p m u) (i : 4*w p u ≤ y p u) :
      Branch p m (max (transform p m u) (sample 12 p m u 0 + loss12 p u))
  | q8 {u : ℝ} (a : 1/12 ≤ h p m) (b : 0.658 ≤ p) (c : p ≤ 0.6702)
      (d : u = max (z p m) 0) (e : u ≤ edge p) (f : Adjusted p m u)
      (g : 2*w p u < n p m u - rExp p m u)
      (i : (10/3)*w p u < y p u ∧ y p u < (51/10)*w p u) :
      Branch p m (max (transform p m u) (sample 8 p m u 0 + loss8 p u))
  | q10 {u : ℝ} (a : 1/12 ≤ h p m) (b : 0.6702 ≤ p) (c : p + u ≤ 5/7)
      (d : u = max (z p m) 0) (e : u ≤ edge p) (f : Adjusted p m u)
      (g : 0.434 < v p u ∧ v p u < 0.62)
      (i : ∃ a b c, momentBudget (v p u) a b c) : Branch p m (max (transform p m u) (sample 10 p m u 0 + loss10 p u))

theorem standard_le {p c : ℝ} (hi : p ≤ 29/42) (hc : c ≤ θ) : standard p c ≤ θ := by
  unfold standard
  unfold θ at *
  exact max_le hc (by linarith)

theorem high_coverage {p m : ℝ} (hh : 1/12 ≤ h p m) (lo : 9/14 ≤ p) (hi : p ≤ 29/42) :
    ∃ e, Branch p m e ∧ e ≤ θ := by
  rcases le_total m 0.4 with hm | hm
  · exact ⟨_, .exponentPair hh lo hm, by unfold θ; linarith⟩
  rcases le_total (edge p) (z p m) with hz | hz
  · rcases le_total m (m₀ p) with h₀ | h₀
    · refine ⟨_, .cubicPair hh lo hm h₀, max_le (by unfold θ; linarith) ?_⟩
      rw [pair_identity lo h₀]
      exact (cubic_lt lo hi h₀).le
    · refine ⟨_, .third hh lo hm hz, standard_le hi ?_⟩
      unfold m₀ at h₀
      linarith
  let u := max (z p m) 0
  have hu : 0 ≤ u := le_max_right _ _
  have he : u ≤ edge p := max_le hz (by unfold edge; linarith)
  have hadj := adjusted lo hi hz
  rcases le_total (5/7) (p + u) with hp | hp
  · refine ⟨_, .firstSecond hh lo hm hz, standard_le hi ?_⟩
    change (10 - p - u)/30 ≤ θ
    unfold θ
    linarith
  rcases le_total p 0.658 with h₁ | h₁
  · refine ⟨_, .q12 hh lo h₁ rfl he hadj (stronger (by linarith) he) ?_,
      max_le (transform_le lo he) (by rw [sample12 he]; exact twelve_le lo h₁ hu)⟩
    unfold w y
    linarith
  rcases le_total p 0.6702 with h₂ | h₂
  · exact ⟨_, .q8 hh h₁ h₂ rfl he hadj (stronger h₂ he) (eighth_range h₁ h₂ he),
      max_le (transform_le lo he) (by rw [sample8 he]; exact (eight_lt h₁ h₂ hu).le)⟩
  · have hv := (tenth_range h₂ hi hu hp).2
    exact ⟨_, .q10 hh h₂ hp rfl he hadj hv (cutoffs hv.1.le hv.2.le),
      max_le (transform_le lo he) (by rw [sample10 he]; exact (ten_lt h₂ hi hu hp).le)⟩

/-- The complete exponent selection, with all endpoints included. -/
theorem coverage {p m : ℝ} (hm : m ≤ 1/2) (hp : p ≤ 29/42) (hh : 0 ≤ h p m) :
    ∃ e, Branch p m e ∧ e ≤ θ := by
  rcases le_total (h p m) (1/12) with hs | hs
  · exact ⟨_, .small hs, max_le (by unfold θ; linarith) (by unfold θ; linarith)⟩
  rcases le_total (9/14) p with h₁ | h₁
  · exact high_coverage hs h₁ hp
  rcases le_total p 0.6255 with h₂ | h₂
  · exact ⟨_, .dual hs h₂, max_le (by unfold θ; linarith) (by unfold θ; norm_num)⟩
  by_cases hw : m ≤ 0.4946 ∨ p ≤ 0.639
  · exact ⟨_, .wang hs h₂ h₁ hw, wang_le h₁ hm hw⟩
  have ml : 0.4946 ≤ m := le_of_not_ge fun a => hw (.inl a)
  have pl : 0.639 ≤ p := le_of_not_ge fun a => hw (.inr a)
  exact ⟨_, .sieve hs pl h₁ ml (sieve_range pl h₁ ml hm), sieve_le h₁ hm⟩

end GaussCircle
