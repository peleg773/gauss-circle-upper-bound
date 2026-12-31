module

public import GaussCircle.TenthTransfer
public import GaussCircle.ArcPatchSmall

/-! From the local inputs of §§2–5 to the tenth moment in (42).
The inputs are needed only for large W. All uses of (5) below are on
the uncut polynomial on the normalized rectangle of Lemma 7. -/
set_option maxHeartbeats 1400000
@[expose] public noncomputable section
namespace GaussCircle.Sampling
open Arc.Horizontal MeasureTheory Envelope Real

/-- The localization, terminal estimates and ray decomposition on
one actual patch. The ambient space for the tiles can include discrete
indices. Both finite index sets can be padded. -/
def PatchInputs (P : Patch) (W s t η : ℝ) : Prop :=
  ∃ (τ : ℝ) (n k : ℕ) (m : Moments (Fin n)) (ν : Measure Patch.Domain)
    (rays : Rays P.probability W τ η),
    t = W^τ ∧ Scale W s τ η ∧
    (∃ (α : Type) (_ : MeasurableSpace α), Nonempty (Spatial α (Fin k) m W s τ η)) ∧
    Nonempty (Caps ν m W s τ η) ∧
    (moment P.probability P.polynomial 10)^(1/10:ℝ) ≤ W^η *
      (W*(m.total 0 10)^(1/10:ℝ) + ∑ r ∈ rays.groups, rays.group r)

def EnvelopeInputs : Prop :=
  ∀ B c : ℝ, 2 ≤ B → 2 ≤ c → ∀ η : ℝ, 0 < η → ∃ R : ℝ, 2 ≤ R ∧
    ∀ T W Y t : ℝ, 4 ≤ T → R ≤ W → W ≤ T → 0 < Y → Y ≤ W^10 →
      1 ≤ t → t ≤ c*W → Order.ten.valid W Y →
        ∀ P : Patch, P.Regular T W Y t B →
          PatchInputs P W (log Y/(6*log W)) t η

theorem local_of_envelope (src : EnvelopeInputs) : LocalTenth := by
  intro B c hb hc η ep
  obtain ⟨R,hr,est⟩ := src B c hb hc (η/7) (by positivity)
  let A := max 1 ((Patch.box B c R).card:ℝ)
  have a : 1 ≤ A := le_max_left ..
  refine ⟨A,zero_lt_one.trans_le a,?_⟩
  intro T W Y t ht hw wt yp yu lo hi valid P g
  have tp : 1 ≤ T := by linarith
  have wp : 0 < W := by linarith
  have tt : 0 < t := by linarith
  have fp := tenth_factor_one hw valid
  rcases le_total W R with small | large
  · apply (Patch.crude g hb hc hw small yp lo hi).trans
    apply (show ((Patch.box B c R).card:ℝ) ≤ A from le_max_right ..).trans
    have lp := Real.one_le_rpow tp ep.le
    have ap := zero_le_one.trans a
    rw [mul_assoc A, mul_assoc A]
    exact le_mul_of_one_le_right ap (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le lp lo) fp)
  obtain ⟨τ,n,k,m,ν,rays,eq,scale,⟨α,ms,⟨sp⟩⟩,⟨caps⟩,sq⟩ :=
    est T W Y t ht large wt yp yu lo hi valid P g
  have q := P.volume_pos (by linarith : 0 < B) yp g
  apply (P.of_envelope q sp scale caps rays eq sq).trans
  rw [show 7*(η/7) = η by ring,Real.rpow_add wp]
  calc
    _ = W^η*t*Order.ten.factor W Y := by rw [Order.factor]; ring
    _ ≤ _ := by
      have c : W^η ≤ A*T^η := (Real.rpow_le_rpow wp.le wt ep.le).trans
        (le_mul_of_one_le_left (by positivity) a)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right c tt.le) (zero_le_one.trans fp)

end GaussCircle.Sampling
