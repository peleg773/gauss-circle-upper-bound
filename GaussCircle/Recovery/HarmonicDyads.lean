/-
Adapted from Marcin Bartosiak's gauss-circle-23-74 (Apache-2.0).
Modified for this project (module paths and Lean version). See PROVENANCE.md.
-/
module

public import GaussCircle.Recovery.DiskReturn
public import GaussCircle.Recovery.SharpFourier
public import GaussCircle.Recovery.CommonPrime.Abel
public import Mathlib.Data.Nat.Log
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Tactic.Ring

set_option maxHeartbeats 2000000
@[expose] public section

noncomputable section
namespace ShortShift.Revision04.HarmonicDyads
open Finset ShortShift.Bridge

def character (j : ℕ) (u : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * j * u : ℝ) : ℂ) * Complex.I)

def phaseSum (f : Phase) (T : ℝ) (a b j : ℕ) : ℂ :=
  ∑ n ∈ Icc a b, character j (f.value T n)

/-- Clipping the last dyad at the prescribed inclusive harmonic cutoff. -/
theorem sum_dyads {G : Type*} [AddCommMonoid G] (J : ℕ) (g : ℕ → G) :
    (∑ h ∈ Ico 1 (J+1), g h) =
      ∑ i ∈ range (Nat.log 2 J + 1), ∑ h ∈ Ico (min (2^i) (J+1))
        (min (2^(i+1)) (J+1)), g h := by
  let e (i : ℕ) := min (2^i) (J+1)
  have mono : Monotone e := fun _ _ h ↦ min_le_min_right _ (Nat.pow_le_pow_right (by decide) h)
  have part (k : ℕ) : (∑ h ∈ Ico (e 0) (e k), g h) =
      ∑ i ∈ range k, ∑ h ∈ Ico (e i) (e (i+1)), g h := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, ← ih, sum_Ico_consecutive _ (mono (Nat.zero_le k)) (mono (Nat.le_succ k))]
  have top : J+1 ≤ 2^(Nat.log 2 J+1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) J
  simpa only [e, pow_zero, min_eq_left (show 1 ≤ J+1 by omega), min_eq_right top] using
    part (Nat.log 2 J+1)

/-- Abel summation on the actual prefix, retaining its normalization by H. -/
theorem weighted_block (w : ℕ → ℝ) (hw : Antitone w) (hpos : ∀ j, 0 ≤ w j)
    {C θ T B : ℝ} (hB : 0 ≤ B) (f : Phase) (b : Block) (hb : b.valid T θ)
    (hwH : w b.H * b.H ≤ C)
    (bound : ∀ c : Block, c.valid T θ → prefixNorm f T c ≤ B) :
    ‖∑ j ∈ Ico b.H b.stop, w j • phaseSum f T b.a b.b j‖ ≤ C*B := by
  obtain ⟨hm, hmt, hml, hh, hj, hs, hs₂, hcut, ha, hbb⟩ := hb
  rw [sum_Ico_eq_sum_range]
  have pref (k : ℕ) (hk : k ≤ b.stop-b.H) :
      ‖∑ i ∈ range k, phaseSum f T b.a b.b (b.H+i)‖ ≤ b.H*B := by
    let c : Block := {b with stop := b.H+k}
    have hc : c.valid T θ := ⟨hm, hmt, hml, hh, hj, by dsimp [c]; omega,
      by dsimp [c]; omega, by dsimp [c]; omega, ha, hbb⟩
    have est := bound c hc
    change ‖∑ j ∈ Ico b.H (b.H+k), phaseSum f T b.a b.b j‖/(b.H:ℝ) ≤ B at est
    rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel_left] at est
    simpa [mul_comm] using (div_le_iff₀ (by exact_mod_cast (show 0 < b.H by omega))).1 est
  have ab := CommonPrime.PrimeSum.abel_antitone (fun i ↦ w (b.H+i))
    (fun i ↦ phaseSum f T b.a b.b (b.H+i)) (b.stop-b.H)
    (fun _ _ h ↦ hw (Nat.add_le_add_left h _)) (fun _ ↦ hpos _) (by positivity) pref
  exact ab.trans (by simpa [mul_assoc] using mul_le_mul_of_nonneg_right hwH hB)

/-- One loss of one binary logarithm, uniform in the clipped physical interval. -/
theorem weighted_harmonics (w : ℕ → ℝ) (hw : Antitone w) (hpos : ∀ j, 0 ≤ w j)
    {C θ T B : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C) (f : Phase)
    (M a b : ℕ) (hm : 1 ≤ M) (hmt : (M:ℝ) ≤ Real.sqrt T)
    (hml : 2*T^θ ≤ M) (ha : M ≤ a) (hbb : b ≤ 2*M)
    (hwH : ∀ j : ℕ, 1 ≤ j → w j * j ≤ C)
    (bound : ∀ c : Block, c.valid T θ → prefixNorm f T c ≤ B) :
    let J := ⌊(M:ℝ)*T^(-θ)⌋₊
    ‖∑ h ∈ Ico 1 (J+1), w h • phaseSum f T a b h‖ ≤ (Nat.log 2 J + 1 : ℕ)* (C*B) := by
  intro J
  rw [sum_dyads]
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ _ ∈ range (Nat.log 2 J+1), C*B := by
      apply sum_le_sum
      intro i _
      let H := 2^i
      have hnext : 2^(i+1) = 2*H := by dsimp [H]; rw [pow_succ, mul_comm]
      by_cases good : H ≤ J
      · let c : Block := ⟨M, H, min (2*H) (J+1), a, b⟩
        have hh : 1 ≤ H := Nat.one_le_two_pow
        have hc : c.valid T θ := ⟨hm,hmt,hml,hh,good, le_min (by change H ≤ 2*H; omega) (by change H ≤ J+1; omega),
          min_le_left .., min_le_right ..,ha,hbb⟩
        rw [hnext, min_eq_left (show 2^i ≤ J+1 by change H ≤ J+1; omega)]
        exact weighted_block w hw hpos hB f c hc (hwH H hh) bound
      · have hb₁ : J+1 ≤ 2^i := by change J+1 ≤ H; omega
        have hb₂ : J+1 ≤ 2^(i+1) := hb₁.trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
        simp [min_eq_right hb₁, min_eq_right hb₂, mul_nonneg hC hB]
    _ = _ := by simp

/-- Normalized positive-frequency form of Vaaler's pointwise theorem. Arrays
are extended by their first coefficient at zero and by zero beyond J. -/
structure VaalerMajorants (J : ℕ) (Q : ℝ := 1) where
  sine : ℕ → ℝ
  fejer : ℕ → ℝ
  sine_nonneg : ∀ h, 0 ≤ sine h
  fejer_nonneg : ∀ h, 0 ≤ fejer h
  sine_antitone : Antitone sine
  fejer_antitone : Antitone fejer
  sine_size : ∀ h : ℕ, 1 ≤ h → sine h * h ≤ Q
  fejer_size : ∀ h : ℕ, 1 ≤ h → fejer h * h ≤ Q
  two_sided : ∀ u : ℝ,
    |SharpFourier.saw u + (∑ h ∈ Ico 1 (J+1), sine h • character h u).im| ≤
      Q/(2*(J+1 : ℕ)) + (∑ h ∈ Ico 1 (J+1), fejer h • character h u).re

def VaalerMajorants.weaken {J : ℕ} {Q R : ℝ} (V : VaalerMajorants J Q) (h : Q ≤ R) :
    VaalerMajorants J R where
  sine := V.sine
  fejer := V.fejer
  sine_nonneg := V.sine_nonneg
  fejer_nonneg := V.fejer_nonneg
  sine_antitone := V.sine_antitone
  fejer_antitone := V.fejer_antitone
  sine_size := fun j hj ↦ (V.sine_size j hj).trans h
  fejer_size := fun j hj ↦ (V.fejer_size j hj).trans h
  two_sided := by
    intro u
    have hc : Q/(2*(J+1:ℕ)) ≤ R/(2*(J+1:ℕ)) := div_le_div_of_nonneg_right h (by positivity)
    linarith only [V.two_sided u, hc]

/-- Sum both sides of Vaaler's estimate before taking norms of either
harmonic polynomial. The two Fourier arrays keep their signs across harmonics. -/
theorem vaaler_sum {J a b : ℕ} {Q : ℝ} (V : VaalerMajorants J Q) (f : Phase) (T : ℝ) :
    |∑ n ∈ Icc a b, SharpFourier.saw (f.value T n)| ≤
      Q*(((Icc a b).card : ℝ)/(2*(J+1 : ℕ))) +
      ‖∑ j ∈ Ico 1 (J+1), V.sine j • phaseSum f T a b j‖ +
      ‖∑ j ∈ Ico 1 (J+1), V.fejer j • phaseSum f T a b j‖ := by
  let poly (w : ℕ → ℝ) (n : ℕ) := ∑ h ∈ Ico 1 (J+1), w h • character h (f.value T n)
  have swap (w : ℕ → ℝ) : ∑ n ∈ Icc a b, poly w n =
      ∑ h ∈ Ico 1 (J+1), w h • phaseSum f T a b h := by
    unfold poly phaseSum
    rw [sum_comm]
    simp only [smul_sum]
  have e := (abs_sum_le_sum_abs (fun n ↦ SharpFourier.saw (f.value T n) + (poly V.sine n).im)
      (Icc a b)).trans (sum_le_sum (s := Icc a b) fun n _ ↦ V.two_sided (f.value T n))
  change |∑ n ∈ Icc a b, (SharpFourier.saw (f.value T n) + (poly V.sine n).im)| ≤
    ∑ n ∈ Icc a b, (Q/(2*(J+1 : ℕ)) + (poly V.fejer n).re) at e
  rw [sum_add_distrib, sum_add_distrib, ← Complex.im_sum, ← Complex.re_sum, swap, swap] at e
  simp only [sum_const, nsmul_eq_mul] at e
  rw [show ((Icc a b).card:ℝ)*(Q/(2*(J+1:ℕ))) = Q*(((Icc a b).card:ℝ)/(2*(J+1:ℕ))) by ring] at e
  have hI := Complex.abs_im_le_norm (∑ h ∈ Ico 1 (J+1), V.sine h • phaseSum f T a b h)
  have hR := Complex.abs_re_le_norm (∑ h ∈ Ico 1 (J+1), V.fejer h • phaseSum f T a b h)
  rw [abs_le] at e hI hR ⊢
  constructor <;> linarith

theorem retained_saw_bound (f : Phase) {θ T B Q : ℝ} (hT : 0 < T) (hB : 0 ≤ B) (hQ : 0 ≤ Q)
    (M a b : ℕ) (hm : 1 ≤ M) (hmt : (M:ℝ) ≤ Real.sqrt T)
    (hml : 2*T^θ ≤ M) (ha : M ≤ a) (hbb : b ≤ 2*M)
    (V : VaalerMajorants ⌊(M:ℝ)*T^(-θ)⌋₊ Q)
    (bound : ∀ c : Block, c.valid T θ → prefixNorm f T c ≤ B) :
    |∑ n ∈ Icc a b, SharpFourier.saw (f.value T n)| ≤
      Q*(T^θ + 2*((Nat.log 2 ⌊(M:ℝ)*T^(-θ)⌋₊+1 : ℕ):ℝ)*B) := by
  let J := ⌊(M:ℝ)*T^(-θ)⌋₊
  have num : ((Icc a b).card : ℝ) ≤ 2*(M:ℝ) := by
    rw [Nat.card_Icc]
    exact_mod_cast (show b+1-a ≤ 2*M by omega)
  have cut : (M:ℝ) ≤ T^θ * ((J:ℝ)+1) := by
    have h := (Nat.lt_floor_add_one ((M:ℝ)*T^(-θ))).le
    rw [Real.rpow_neg hT.le, ← div_eq_mul_inv] at h
    simpa [J, Real.rpow_neg hT.le, div_eq_mul_inv, mul_comm] using (div_le_iff₀ (Real.rpow_pos_of_pos hT θ)).1 h
  have const : ((Icc a b).card : ℝ)/(2*(J+1 : ℕ)) ≤ T^θ := by
    apply (div_le_iff₀ (by positivity)).2
    push_cast
    nlinarith
  have hs := weighted_harmonics V.sine V.sine_antitone V.sine_nonneg hB hQ
    f M a b hm hmt hml ha hbb V.sine_size bound
  have hf := weighted_harmonics V.fejer V.fejer_antitone V.fejer_nonneg hB hQ
    f M a b hm hmt hml ha hbb V.fejer_size bound
  have h := vaaler_sum (a:=a) (b:=b) V f T
  dsimp only at hs hf
  dsimp [J] at const
  nlinarith [mul_le_mul_of_nonneg_left const hQ]

theorem short_saw_bound (f : Phase) (T : ℝ) (M a b : ℕ) {θ : ℝ}
    (hm : 1 ≤ M) (ha : M ≤ a) (hbb : b ≤ 2*M) (hshort : (M:ℝ) < 2*T^θ) :
    |∑ n ∈ Icc a b, SharpFourier.saw (f.value T n)| ≤ 2*T^θ := by
  have hs (u : ℝ) : |SharpFourier.saw u| ≤ 1/2 := by
    rw [SharpFourier.saw, abs_le]
    constructor <;> linarith [Int.floor_le u, Int.lt_floor_add_one u]
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ _ ∈ Icc a b, (1/2:ℝ) := sum_le_sum fun n _ ↦ hs _
    _ = ((Icc a b).card : ℝ)/2 := by simp [div_eq_mul_inv]
    _ ≤ M := by
      rw [Nat.card_Icc, div_le_iff₀ (by norm_num : (0:ℝ)<2)]
      exact_mod_cast (show b+1-a ≤ M*2 by omega)
    _ ≤ _ := hshort.le

/-- Sum a clipped physical length interval from 1 to N, including empty
terminal blocks. At most one binary logarithm is paid in each variable. -/
theorem phase_prefix_log (f : Phase) {θ T B Q : ℝ} (hQ : 1 ≤ Q) (hT : 1 ≤ T) (hθ : 0 ≤ θ)
    (hB : 0 ≤ B) (N : ℕ) (hN : (N:ℝ) ≤ Real.sqrt T)
    (vaaler : ∀ J : ℕ, 1 ≤ J → J ≤ N → VaalerMajorants J Q)
    (bound : ∀ c : Block, c.valid T θ → prefixNorm f T c ≤ B) :
    |∑ n ∈ Ico 1 (N+1), SharpFourier.saw (f.value T n)| ≤
      Q*(2*((Nat.log 2 N+1 : ℕ):ℝ)^2*(T^θ+B)) := by
  let L : ℝ := ((Nat.log 2 N+1 : ℕ):ℝ)
  have hl : 1 ≤ L := by dsimp [L]; exact_mod_cast (Nat.succ_pos (Nat.log 2 N))
  have hp := Real.rpow_pos_of_pos (zero_lt_one.trans_le hT) θ
  rw [sum_dyads]
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ _ ∈ range (Nat.log 2 N+1), Q*(2*L*(T^θ+B)) := by
      apply sum_le_sum
      intro i _
      let M := 2^i
      let b := min (2*M) (N+1)-1
      have hm : 1 ≤ M := Nat.one_le_two_pow
      have hnext : 2^(i+1) = 2*M := by dsimp [M]; rw [pow_succ, mul_comm]
      by_cases good : M ≤ N
      · have hb : b ≤ 2*M := by dsimp [b]; omega
        have he : min (2*M) (N+1) = b+1 := by dsimp [b]; omega
        rw [hnext, min_eq_left (show 2^i ≤ N+1 by change M ≤ N+1; omega), he, Ico_add_one_right_eq_Icc]
        by_cases short : (M:ℝ) < 2*T^θ
        · apply (short_saw_bound f T M M b hm le_rfl hb short).trans
          calc
            _ ≤ 2*L*(T^θ+B) := by
              nlinarith [mul_nonneg (sub_nonneg.mpr hl) hp.le, mul_nonneg (zero_le_one.trans hl) hB]
            _ ≤ _ := le_mul_of_one_le_left (by positivity) hQ
        · have hret := le_of_not_gt short
          let J := ⌊(M:ℝ)*T^(-θ)⌋₊
          have hj₁ : 1 ≤ J := by
            apply (Nat.one_le_floor_iff _).mpr
            rw [Real.rpow_neg (zero_le_one.trans hT), ← div_eq_mul_inv, le_div_iff₀ hp, one_mul]
            linarith
          have hj₂ : J ≤ N := by
            have hu := Real.rpow_le_one_of_one_le_of_nonpos hT (neg_nonpos.mpr hθ)
            apply (Nat.floor_le_of_le (n:=M) ?_).trans good
            simpa using mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α:=ℝ) M)
          have hlog : ((Nat.log 2 J+1 : ℕ):ℝ) ≤ L := by
            dsimp [L]
            exact_mod_cast Nat.add_le_add_right (Nat.log_mono_right hj₂) 1
          have h := retained_saw_bound f (zero_lt_one.trans_le hT) hB (zero_le_one.trans hQ) M M b hm
            ((by exact_mod_cast good : (M:ℝ) ≤ N).trans hN) hret le_rfl hb (vaaler J hj₁ hj₂) bound
          apply h.trans
          apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans hQ)
          change T ^ θ + 2 * ((Nat.log 2 J+1 : ℕ):ℝ)*B ≤ _
          nlinarith [mul_le_mul_of_nonneg_right hlog hB, mul_nonneg (sub_nonneg.mpr hl) hp.le]
      · have hb₁ : N+1 ≤ 2^i := by change N+1 ≤ M; omega
        have hb₂ : N+1 ≤ 2^(i+1) := hb₁.trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
        simp only [min_eq_right hb₁, min_eq_right hb₂, Ico_self, sum_empty, abs_zero]
        positivity
    _ = _ := by simp [L]; ring

theorem phase_prefix_uniform (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : Phase) (θ T B : ℝ) (N : ℕ) (Q : ℝ), 1 ≤ Q →
    1 ≤ T → 0 ≤ θ → 0 ≤ B → (N : ℝ) ≤ Real.sqrt T →
    (∀ J : ℕ, 1 ≤ J → J ≤ N → VaalerMajorants J Q) →
    (∀ c : Block, c.valid T θ → prefixNorm f T c ≤ B) →
    |∑ n ∈ Ico 1 (N+1), SharpFourier.saw (f.value T n)| ≤ Q*(C*T^δ*(T^θ+B)) := by
  let η := δ/2
  have hη : 0 < η := half_pos hδ
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let K := 1 + (η * Real.log 2)⁻¹
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨2*K^2, by positivity, ?_⟩
  intro f θ T B N Q hQ hT hθ hB hN V bound
  have htpos := zero_lt_one.trans_le hT
  have hpower : 1 ≤ T^η := Real.one_le_rpow hT hη.le
  have hl : ((Nat.log 2 N+1 : ℕ):ℝ) ≤ K*T^η := by
    obtain rfl | hn := eq_or_ne N 0
    · simp only [Nat.log_zero_right, zero_add, Nat.cast_one]
      dsimp [K]
      nlinarith [mul_nonneg (inv_nonneg.mpr (mul_nonneg hη.le h₂.le)) (zero_le_one.trans hpower)]
    have hn0 : (0:ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hnt : (N:ℝ) ≤ T := hN.trans (Real.sqrt_le_self_iff.2 (Or.inr hT))
    have hlog := (Real.log_le_log hn0 hnt).trans (Real.log_le_rpow_div htpos.le hη)
    have hnat := Real.natLog_le_logb N 2
    simp only [Real.logb, Nat.cast_ofNat] at hnat
    have h' := (le_div_iff₀ h₂).1 hnat
    have h'' := (le_div_iff₀ hη).1 hlog
    dsimp [K]
    push_cast
    have div : ((Nat.log 2 N:ℕ):ℝ) ≤ T^η * (η * Real.log 2)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (mul_pos hη h₂)]
      nlinarith [mul_le_mul_of_nonneg_right h' hη.le]
    linarith [show (1+(η*Real.log 2)⁻¹)*T^η = T^η + T^η*(η*Real.log 2)⁻¹ by ring]
  have hs := phase_prefix_log f hQ hT hθ hB N hN V bound
  apply hs.trans
  apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans hQ)
  apply mul_le_mul_of_nonneg_right _ (add_nonneg (Real.rpow_nonneg htpos.le _) hB)
  have hsq := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) (Nat.log 2 N+1)) hl 2
  have hp : (T^η)^2 = T^δ := by
    rw [sq, ← Real.rpow_add htpos, show η+η=δ by dsimp [η]; ring]
  nlinarith [show (K*T^η)^2 = K^2*T^δ by rw [mul_pow,hp]]

/-- Weak two-sided approximants can carry a uniform subpower cost.
Only their Fourier arrays and pointwise bound enter the hypothesis. -/
def SubpowerMajorants : Prop := ∀ η : ℝ, 0 < η → ∃ E : ℝ, 1 ≤ E ∧
  ∀ (T : ℝ), 1 ≤ T → ∀ J : ℕ, 1 ≤ J → (J:ℝ) ≤ T →
    Nonempty (VaalerMajorants J (E*T^η))

theorem phase_prefix (V : SubpowerMajorants) (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : Phase) (θ T B : ℝ) (N : ℕ),
    1 ≤ T → 0 ≤ θ → 0 ≤ B → (N : ℝ) ≤ Real.sqrt T →
    (∀ c : Block, c.valid T θ → prefixNorm f T c ≤ B) →
    |∑ n ∈ Ico 1 (N+1), SharpFourier.saw (f.value T n)| ≤ C*T^δ*(T^θ+B) := by
  let η := δ/2
  have hη : 0 < η := half_pos hδ
  obtain ⟨E,hE,models⟩ := V η hη
  obtain ⟨C,hC,est⟩ := phase_prefix_uniform η hη
  refine ⟨E*C, mul_pos (zero_lt_one.trans_le hE) hC, ?_⟩
  intro f θ T B N hT hθ hB hN bound
  have hQ := one_le_mul_of_one_le_of_one_le hE (Real.one_le_rpow hT hη.le)
  have h := est f θ T B N (E*T^η) hQ hT hθ hB hN (fun J hj hJN ↦
    Classical.choice (models T hT J hj ((by exact_mod_cast hJN : (J:ℝ) ≤ N).trans
      (hN.trans (Real.sqrt_le_self_iff.2 (Or.inr hT)))))) bound
  apply h.trans_eq
  have hp : T^η*T^η = T^δ := by
    rw [← Real.rpow_add (zero_lt_one.trans_le hT), show η+η=δ by dsimp [η]; ring]
  rw [← hp]
  ring

theorem subpower_of_vaaler (V : ∀ J : ℕ, 1 ≤ J → VaalerMajorants J) : SubpowerMajorants := by
  intro η hη
  refine ⟨1, le_rfl, ?_⟩
  intro T hT J hj _
  exact ⟨(V J hj).weaken (by simpa using Real.one_le_rpow hT hη.le)⟩

end ShortShift.Revision04.HarmonicDyads
