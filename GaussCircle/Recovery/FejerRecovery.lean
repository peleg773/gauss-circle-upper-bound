/-
Adapted from Marcin Bartosiak's gauss-circle-23-74 (Apache-2.0).
Modified for this project (module paths and Lean version). See PROVENANCE.md.
-/
module

public import GaussCircle.Recovery.FourierContract
public import GaussCircle.Recovery.SawFejer
public import GaussCircle.Recovery.SawSpectrum

set_option maxHeartbeats 2000000
@[expose] public section

noncomputable section
namespace ShortShift.Revision04.FejerRecovery
open Finset CommonPrime ShortShift.Bridge SharpFourier HarmonicDyads SawSpectrum

theorem osc_char (h : ℕ) (u : ℝ) : osc ((h:ℝ)*u) = ShortShift.Revision04.HarmonicDyads.character h u := by
  dsimp [osc,ShortShift.Revision04.HarmonicDyads.character]
  push_cast
  congr 1
  ring

theorem kernel_zero (K h : ℕ) (hle : K ≤ h) : fejerFactor K (h:ℤ) = 0 := by
  simp [fejerFactor, Nat.sub_eq_zero_of_le hle]

theorem pad {J K : ℕ} (hK : K ≤ J+1) (g : ℕ → ℂ) (hz : ∀ h, K ≤ h → g h=0) :
    (∑ j ∈ range K, g (j+1)) = ∑ h ∈ Ico 1 (J+1), g h := by
  rw [sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel_right]
  have align : (∑ j ∈ range J, g (1+j)) = ∑ j ∈ range J, g (j+1) := by
    simp only [Nat.add_comm 1]
  rw [align]
  by_cases hj : K ≤ J
  · apply sum_subset (range_mono hj)
    intro j _ hj
    exact hz _ (by have := mt mem_range.mpr hj; omega)
  · have eq : K = J+1 := by omega
    rw [eq,sum_range_succ,hz _ eq.le,add_zero]

theorem kernel_window (J K : ℕ) (hK : 0 < K) (hL : K ≤ J+1) (u : ℝ) :
    fejerKernel K u = 1 + 2*(∑ h ∈ Ico 1 (J+1), fejerFactor K (h:ℤ) • ShortShift.Revision04.HarmonicDyads.character h u).re := by
  rw [fejer_cosines K hK]
  simp_rw [osc_char]
  rw [pad hL (fun h ↦ fejerFactor K (h:ℤ) • ShortShift.Revision04.HarmonicDyads.character h u) (fun h hh ↦ by
    simp [kernel_zero K h hh])]

def rate (J : ℕ) := 256*(1+Real.log (J+1:ℕ))*((Nat.log 2 (J+1)+1:ℕ):ℝ)

def majorants (J : ℕ) (hj : 1 ≤ J) : VaalerMajorants J (rate J) := by
  let L := J+1
  let m := Nat.log 2 L
  let A := 128*(1+Real.log (L:ℝ))/(L:ℝ)
  have hL : 2 ≤ L := by dsimp [L]; omega
  have hLpos : 0 < (L:ℝ) := by positivity
  have hlog : 0 ≤ Real.log (L:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ L by omega))
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hk (i : ℕ) (hi : i ∈ range (m+1)) : 2^i ≤ L := by
    apply (Nat.pow_le_pow_right (by decide : 0 < 2) (show i ≤ m by have := mem_range.mp hi; omega)).trans
    exact Nat.pow_log_le_self _ (by omega)
  have cpos : 1 ≤ rate J := by
    change 1 ≤ 256*(1+Real.log (L:ℝ))*((m+1:ℕ):ℝ)
    push_cast
    nlinarith [Nat.cast_nonneg (α:=ℝ) m, mul_nonneg hlog (Nat.cast_nonneg (α:=ℝ) m)]
  let B (h : ℕ) := (2*A)*(∑ i ∈ range (m+1), fejerFactor (2^i) (h:ℤ))
  refine ⟨fun h ↦ sineWeight L (max 1 h), B, fun h ↦ sineWeight_nonneg ..,
    fun h ↦ mul_nonneg (by positivity) (sum_nonneg fun i _ ↦ (fejerFactor_bounds ..).1),
    sineWeight_antitone L, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    exact mul_le_mul_of_nonneg_left (sum_le_sum fun k _ ↦ fejerFactor_antitone (2^k) hij)
      (by positivity)
  · intro h hh
    rw [max_eq_right hh]
    exact (sineWeight_size L h (by omega)).trans cpos
  · intro h _
    have one (i : ℕ) (hi : i ∈ range (m+1)) : fejerFactor (2^i) (h:ℤ)*h ≤ (L:ℝ) := by
      by_cases good : h ≤ 2^i
      · exact (mul_le_of_le_one_left (Nat.cast_nonneg _) (fejerFactor_bounds ..).2).trans
          (by exact_mod_cast good.trans (hk i hi))
      · rw [kernel_zero _ _ (by omega),zero_mul]
        positivity
    dsimp [B]
    rw [mul_assoc, sum_mul]
    calc
      _ ≤ (2*A)*(∑ _ ∈ range (m+1), (L:ℝ)) :=
        mul_le_mul_of_nonneg_left (sum_le_sum one) (by positivity)
      _ = _ := by
        change 2*A*(∑ _ ∈ range (m+1), (L:ℝ)) = 256*(1+Real.log (L:ℝ))*((m+1:ℕ):ℝ)
        simp only [sum_const,card_range,nsmul_eq_mul,A]
        field_simp
        ring
  · intro u
    have hcap : (L:ℝ) ≤ 2*(2:ℝ)^m := by
      exact_mod_cast (by simpa [m,pow_succ,mul_comm] using
        (Nat.lt_pow_succ_log_self (by decide : 1 < 2) L).le : L ≤ 2*2^m)
    have point := Fejer.saw_dyadic_majorant L m hL hcap u
    change |saw u - Fejer.sawConvolution L u| ≤ A * ∑ i ∈ range (m+1), fejerKernel (2^i) u at point
    have wave : Fejer.sawConvolution L u = -(∑ h ∈ Ico 1 (J+1), sineWeight L (max 1 h) • ShortShift.Revision04.HarmonicDyads.character h u).im := by
      rw [Fejer.sawConvolution, convolved_sines]
      simp_rw [osc_char]
      rw [pad (J:=J) (K:=L) le_rfl (fun h ↦ sineWeight L h • ShortShift.Revision04.HarmonicDyads.character h u) (fun h hh ↦ by
        simp [sineWeight,kernel_zero L h hh])]
      congr 2
      apply sum_congr rfl
      intro h hh
      rw [max_eq_right (mem_Ico.mp hh).1]
    rw [wave, sub_neg_eq_add] at point
    apply point.trans_eq
    have sums : (∑ i ∈ range (m+1), fejerKernel (2^i) u) =
        ∑ i ∈ range (m+1), (1 + 2*(∑ h ∈ Ico 1 (J+1), fejerFactor (2^i) (h:ℤ) • ShortShift.Revision04.HarmonicDyads.character h u).re) :=
      sum_congr rfl fun i hi ↦ kernel_window J (2^i) (by positivity) (hk i hi) u
    have freq : (∑ h ∈ Ico 1 (J+1), B h • ShortShift.Revision04.HarmonicDyads.character h u).re =
        (2*A)*(∑ i ∈ range (m+1), (∑ h ∈ Ico 1 (J+1), fejerFactor (2^i) (h:ℤ) • ShortShift.Revision04.HarmonicDyads.character h u).re) := by
      have he : (∑ h ∈ Ico 1 (J+1), B h • ShortShift.Revision04.HarmonicDyads.character h u) =
          (2*A) • ∑ i ∈ range (m+1), ∑ h ∈ Ico 1 (J+1), fejerFactor (2^i) (h:ℤ) • ShortShift.Revision04.HarmonicDyads.character h u := by
        simp only [B,mul_smul,sum_smul,smul_sum]
        exact sum_comm
      rw [he, Complex.smul_re, smul_eq_mul, Complex.re_sum]
    have center : A*((m+1:ℕ):ℝ) = rate J/(2*(J+1:ℕ)) := by
      change A*((m+1:ℕ):ℝ) = (256*(1+Real.log (L:ℝ))*((m+1:ℕ):ℝ))/(2*(L:ℝ))
      dsimp [A]
      ring
    rw [sums, sum_add_distrib, ← mul_sum, freq, ← center]
    simp only [sum_const, card_range, nsmul_eq_mul, mul_one]
    ring

theorem subpower : SubpowerMajorants := by
  intro η hη
  let d := η/2
  have hd : 0 < d := half_pos hη
  let K := (2:ℝ)^d/d
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hl₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let E := 256*(1+K)*(1+K/(Real.log 2))
  have hE : 1 ≤ E := by
    dsimp [E]
    nlinarith [div_nonneg hK hl₂.le, mul_nonneg hK (div_nonneg hK hl₂.le)]
  refine ⟨E,hE,?_⟩
  intro T hT J hJ hJT
  refine ⟨(majorants J hJ).weaken ?_⟩
  let L := J+1
  have hL : 0 < (L:ℝ) := by dsimp [L]; positivity
  have lim : (L:ℝ) ≤ 2*T := by dsimp [L]; push_cast; linarith
  have pow1 : 1 ≤ T^d := Real.one_le_rpow hT hd.le
  have hp := Real.rpow_pos_of_pos (zero_lt_one.trans_le hT) d
  have size := (Real.rpow_le_rpow hL.le lim hd.le)
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (zero_le_one.trans hT)] at size
  have hlog : Real.log (L:ℝ) ≤ K*T^d := by
    apply (Real.log_le_rpow_div hL.le hd).trans
    dsimp [K]
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right size hd.le
  have hnat := Real.natLog_le_logb L 2
  simp only [Real.logb, Nat.cast_ofNat] at hnat
  have h₁ : 1+Real.log (L:ℝ) ≤ (1+K)*T^d := by linarith
  have h₂ : ((Nat.log 2 L+1:ℕ):ℝ) ≤ (1+K/(Real.log 2))*T^d := by
    push_cast
    rw [add_mul,one_mul,div_mul_eq_mul_div]
    linarith [hnat.trans (div_le_div_of_nonneg_right hlog hl₂.le)]
  have hposlog : 0 ≤ Real.log (L:ℝ) := Real.log_nonneg (by dsimp [L]; exact_mod_cast (show 1 ≤ J+1 by omega))
  have h := mul_le_mul h₁ h₂ (Nat.cast_nonneg _) (by positivity)
  have he : T^d*T^d=T^η := by
    rw [← Real.rpow_add (zero_lt_one.trans_le hT), show d+d=η by dsimp [d]; ring]
  change 256*(1+Real.log (L:ℝ))*((Nat.log 2 L+1:ℕ):ℝ) ≤ E*T^η
  rw [← he]
  dsimp only [E]
  nlinarith only [h]

/-- Fourier recovery for all T ≥ 1, obtained
from the centered sawtooth convolution and its dyadic Fejér majorant. -/
theorem fourier_recovery {θ : ℝ} (hθ : 0 ≤ θ) : FourierRecovery θ :=
  FourierContract.fourier_recovery hθ subpower

end ShortShift.Revision04.FejerRecovery
