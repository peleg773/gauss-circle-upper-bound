module

public import GaussCircle.DescentRays

/-! Logarithmic spacing of reduced ratios for [C, (4.16)].
For integers up to M the cross products are at most M². Distinct
log ratios therefore have gap at least M⁻², without any lower cutoff
on the ratios. -/
@[expose] public noncomputable section
namespace GaussCircle.Dual.MonomialSpacing
open Finset Real

/-- Both entries are positive integers at most M. -/
structure InBox (M : ℝ) (p : ℕ × ℕ) : Prop where
  pos₁ : 0 < p.1
  pos₂ : 0 < p.2
  le₁ : (p.1 : ℝ) ≤ M
  le₂ : (p.2 : ℝ) ≤ M

def factor (p : ℕ × ℕ) := p.1.gcd p.2

def reduce (p : ℕ × ℕ) := (p.1 / factor p, p.2 / factor p)

def logRatio (a : ℝ) (p : ℕ × ℕ) := a * (log p.1 - log p.2)

variable {M : ℝ} {p q : ℕ × ℕ}

theorem InBox.factor_mem (hp : InBox M p) : factor p ∈ Icc 1 ⌊M⌋₊ :=
  mem_Icc.mpr ⟨Nat.gcd_pos_of_pos_left _ hp.pos₁,
    (Nat.gcd_le_left _ hp.pos₁).trans (Nat.le_floor hp.le₁)⟩

theorem restore (p : ℕ × ℕ) :
    ((reduce p).1 * factor p, (reduce p).2 * factor p) = p :=
  Prod.ext (Nat.div_mul_cancel (Nat.gcd_dvd_left ..)) (Nat.div_mul_cancel (Nat.gcd_dvd_right ..))

theorem InBox.reduced (hp : InBox M p) :
    InBox (M / factor p) (reduce p) ∧ (reduce p).1.Coprime (reduce p).2 := by
  have hd := Nat.gcd_pos_of_pos_left p.2 hp.pos₁
  have hd' : 0 < (factor p : ℝ) := Nat.cast_pos.mpr hd
  have left : ((reduce p).1 : ℝ) = (p.1 : ℝ) / factor p :=
    Nat.cast_div (Nat.gcd_dvd_left ..) hd'.ne'
  have right : ((reduce p).2 : ℝ) = (p.2 : ℝ) / factor p :=
    Nat.cast_div (Nat.gcd_dvd_right ..) hd'.ne'
  refine ⟨⟨?_, ?_, ?_, ?_⟩, Nat.coprime_div_gcd_div_gcd hd⟩
  · exact Nat.cast_pos (α := ℝ) |>.mp (left.symm ▸ div_pos (Nat.cast_pos.mpr hp.pos₁) hd')
  · exact Nat.cast_pos (α := ℝ) |>.mp (right.symm ▸ div_pos (Nat.cast_pos.mpr hp.pos₂) hd')
  · rw [left]
    exact div_le_div_of_nonneg_right hp.le₁ hd'.le
  · rw [right]
    exact div_le_div_of_nonneg_right hp.le₂ hd'.le

theorem InBox.logRatio_reduce (hp : InBox M p) (a : ℝ) :
    logRatio a (reduce p) = logRatio a p := by
  have hd : 0 < (factor p : ℝ) := Nat.cast_pos.mpr (mem_Icc.mp hp.factor_mem).1
  have h₁ : 0 < (p.1 : ℝ) := Nat.cast_pos.mpr hp.pos₁
  have h₂ : 0 < (p.2 : ℝ) := Nat.cast_pos.mpr hp.pos₂
  unfold logRatio reduce
  dsimp only
  unfold factor at hd ⊢
  rw [Nat.cast_div (Nat.gcd_dvd_left ..) hd.ne', Nat.cast_div (Nat.gcd_dvd_right ..) hd.ne',
    log_div h₁.ne' hd.ne', log_div h₂.ne' hd.ne', sub_sub_sub_cancel_right]

private theorem cross (hp : InBox M p) (hq : InBox M q) (a : ℝ) :
    logRatio a q - logRatio a p =
      a * (log (↑(q.1*p.2) : ℝ) - log (↑(p.1*q.2) : ℝ)) := by
  have p₁ : 0 < (p.1 : ℝ) := Nat.cast_pos.mpr hp.pos₁
  have p₂ : 0 < (p.2 : ℝ) := Nat.cast_pos.mpr hp.pos₂
  have q₁ : 0 < (q.1 : ℝ) := Nat.cast_pos.mpr hq.pos₁
  have q₂ : 0 < (q.2 : ℝ) := Nat.cast_pos.mpr hq.pos₂
  rw [Nat.cast_mul, Nat.cast_mul, log_mul q₁.ne' p₂.ne', log_mul p₁.ne' q₂.ne']
  unfold logRatio
  ring

theorem logRatio_injective {a : ℝ} (ha : 1 ≤ a) (hp : InBox M p) (hq : InBox M q)
    (cp : p.1.Coprime p.2) (cq : q.1.Coprime q.2)
    (same : logRatio a p = logRatio a q) : p = q := by
  have ap : 0 < a := zero_lt_one.trans_le ha
  have h := cross hp hq a
  rw [same, sub_self] at h
  have e := sub_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left ap.ne')
  have eq : q.1*p.2 = p.1*q.2 := by
    have u : 0 < (↑(q.1*p.2) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hq.pos₁ hp.pos₂)
    have v : 0 < (↑(p.1*q.2) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hp.pos₁ hq.pos₂)
    exact Nat.cast_injective (R := ℝ) (log_injOn_pos u v e)
  have eq₂ : p.2 = q.2 := by
    have f := congrArg (fun n => Nat.gcd n (q.2*p.2)) eq
    change Nat.gcd (q.1*p.2) (q.2*p.2) = Nat.gcd (p.1*q.2) (q.2*p.2) at f
    rw [Nat.gcd_mul_right, cq.gcd_eq_one, mul_comm q.2 p.2,
      Nat.gcd_mul_right, cp.gcd_eq_one, one_mul, one_mul] at f
    exact f
  rw [← eq₂] at eq
  exact Prod.ext (Nat.eq_of_mul_eq_mul_right hp.pos₂ eq.symm) eq₂

private theorem integer_log_gap {u v : ℕ} (hu : 0 < u) (hv : 0 < v)
    (cap : (v : ℝ) ≤ M^2) (lt : log u < log v) : (M^2)⁻¹ ≤ log v - log u := by
  have up : 0 < (u : ℝ) := Nat.cast_pos.mpr hu
  have vp : 0 < (v : ℝ) := Nat.cast_pos.mpr hv
  have l : u < v := by exact_mod_cast (log_lt_log_iff up vp).mp lt
  have l' : (u : ℝ) + 1 ≤ v := by exact_mod_cast Nat.succ_le_of_lt l
  have h := log_le_sub_one_of_pos (div_pos up vp)
  rw [log_div up.ne' vp.ne'] at h
  refine (inv_anti₀ vp cap).trans ?_
  have frac : (u : ℝ) / v + (v : ℝ)⁻¹ ≤ 1 := by
    rw [← one_div, ← add_div, div_le_one vp]
    exact l'
  linarith only [h, frac]

theorem logRatio_gap {a : ℝ} (ha : 1 ≤ a) (hp : InBox M p) (hq : InBox M q)
    (lt : logRatio a p < logRatio a q) : (M^2)⁻¹ ≤ logRatio a q - logRatio a p := by
  have ap : 0 < a := zero_lt_one.trans_le ha
  have l := sub_pos.mpr lt
  rw [cross hp hq] at l ⊢
  have h := pos_of_mul_pos_right l ap.le
  have cap : (↑(q.1*p.2) : ℝ) ≤ M^2 := by
    rw [Nat.cast_mul, sq]
    exact mul_le_mul hq.le₁ hp.le₂ (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans hq.le₁)
  exact (integer_log_gap (Nat.mul_pos hp.pos₁ hq.pos₂) (Nat.mul_pos hq.pos₁ hp.pos₂)
    cap (sub_pos.mp h)).trans (le_mul_of_one_le_left h.le ha)

end GaussCircle.Dual.MonomialSpacing
