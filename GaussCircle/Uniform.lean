module

public import GaussCircle.Reciprocal

/-! Vary the truncation exponent between θ and 1/3. The disk estimate
requires only blocks which are actually retained at this cutoff. -/
@[expose] public noncomputable section
namespace GaussCircle

def DiskEstimate (σ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 4 ≤ T →
    |error T| ≤ C * T ^ (σ + ε)

def RadiusEstimate (σ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 2 ≤ r →
    |error (r^2)| ≤ C * r ^ (σ + ε)

theorem radius_of_disk {σ : ℝ} (bound : DiskEstimate σ) : RadiusEstimate (2*σ) := by
  intro ε hε
  obtain ⟨C,hC,H⟩ := bound (ε/2) (half_pos hε)
  refine ⟨C,hC,fun r hr => ?_⟩
  rw [show 2*σ + ε = 2*(σ + ε/2) by ring,
    Real.rpow_mul (by linarith : 0 ≤ r), Real.rpow_two]
  exact H _ (by nlinarith)

namespace Prefix

theorem valid_mono {T σ : ℝ} {b : ShortShift.Bridge.Block}
    (hT : 4 ≤ T) (hσ : θ ≤ σ) (hb : b.valid T σ) : b.valid T θ := by
  obtain ⟨hm,hs,hm',hh,hc,hl,hu,hu',ha,hb'⟩ := hb
  have ht : 1 ≤ T := by linarith
  have hcut := Nat.floor_mono (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le ht (neg_le_neg hσ)) (Nat.cast_nonneg b.M))
  exact ⟨hm,hs,(mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le ht hσ) (by norm_num : (0:ℝ) ≤ 2)).trans hm',
    hh,hc.trans hcut,hl,hu,hu'.trans (Nat.add_le_add_right hcut 1),ha,hb'⟩

theorem cutoff {T σ : ℝ} {b : ShortShift.Bridge.Block}
    (hT : 4 ≤ T) (hσ : θ ≤ σ) (hb : b.valid T σ) (f : ShortShift.Bridge.Phase) :
    (block f b (by linarith) (valid_mono hT hσ hb)).p ≤ 1 - σ := by
  have ht : 1 < T := by linarith
  have ht' : 0 < T := by linarith
  have hm : 0 < (b.M : ℝ) := by exact_mod_cast (show 0 < b.M from hb.1)
  have hh : 0 < (b.H : ℝ) := by exact_mod_cast (show 0 < b.H from hb.2.2.2.1)
  have hc : (b.H : ℝ) ≤ b.M * T ^ (-σ) :=
    (Nat.cast_le.mpr hb.2.2.2.2.1).trans (Nat.floor_le (by positivity))
  have hlog : Real.logb T b.H ≤ Real.logb T b.M + (-σ) := by
    apply (Real.logb_le_iff_le_rpow ht hh).mpr
    rwa [Real.rpow_add ht', Real.rpow_logb ht' ht.ne' hm]
  change 1 + Real.logb T b.H - Real.logb T b.M ≤ 1 - σ
  linarith

/-- Only the integer dyads and inclusive clips generated in the Fourier
reduction are needed. The constant must work for all of them. -/
def RetainedEstimate (σ : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 4 ≤ T →
    ∀ (f : ShortShift.Bridge.Phase) (b : ShortShift.Bridge.Block), b.valid T σ →
      ShortShift.Bridge.prefixNorm f T b ≤ C * T ^ (σ + η)

theorem disk_of_retained {σ : ℝ} (hσ : 0 ≤ σ) (est : RetainedEstimate σ) :
    DiskEstimate σ := by
  intro ε hε
  have h := half_pos hε
  obtain ⟨A,hA,ha⟩ := ShortShift.Revision04.FejerRecovery.fourier_recovery hσ _ h
  obtain ⟨C,hC,hc⟩ := est _ h
  refine ⟨A*(1+C),by positivity,fun T hT => ?_⟩
  have ht : 0 < T := by linarith
  have hpow : T ^ σ ≤ T ^ (σ + ε/2) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  calc
    |error T| ≤ A * T ^ (ε/2) * (T ^ σ + C * T ^ (σ + ε/2)) :=
      ha T (by linarith) _ (by positivity) (hc T hT)
    _ ≤ A * T ^ (ε/2) * (T ^ (σ + ε/2) + C * T ^ (σ + ε/2)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = A * (1+C) * T ^ (σ + ε) := by
      rw [show σ + ε = ε/2 + (σ + ε/2) by ring, Real.rpow_add ht (ε/2) (σ + ε/2)]
      ring

end Prefix
end GaussCircle
