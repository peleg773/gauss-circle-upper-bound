/-
Adapted from Marcin Bartosiak's gauss-circle-23-74 (Apache-2.0).
Modified for this project (module paths and Lean version). See PROVENANCE.md.
-/
module

public import GaussCircle.Recovery.CommonPrime.Representation
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.NumberTheory.Zsqrtd.QuadraticReciprocity

set_option maxHeartbeats 2000000
@[expose] public section
noncomputable section
namespace CommonPrime
open Finset

private theorem inert_divides {p : ℕ} (hp : p.Prime) (hr : p%4 = 3) {s t : ℤ}
    (h : (p : ℤ) ∣ s^2+t^2) : (p : ℤ) ∣ s ∧ (p : ℤ) ∣ t := by
  let : Fact p.Prime := ⟨hp⟩
  let z : GaussianInt := ⟨s,t⟩
  have hn : z.norm = s^2+t^2 := by simp [z,Zsqrtd.norm,sq]
  have hg : (p : GaussianInt) ∣ z * star z := by
    rw [← Zsqrtd.norm_eq_mul_conj,hn]
    obtain ⟨k,hk⟩ := h
    exact ⟨k,by rw [hk]; push_cast; rfl⟩
  have hd : (p : GaussianInt) ∣ z := by
    rcases ((GaussianInt.prime_iff_mod_four_eq_three_of_nat_prime p).mpr hr).dvd_or_dvd hg with h | h
    · exact h
    · obtain ⟨k,hk⟩ := h
      exact ⟨star k,by simpa [mul_comm] using congrArg star hk⟩
  obtain ⟨k,hk⟩ := hd
  exact ⟨⟨k.re,by simpa [z,Zsqrtd.re_mul] using congrArg Zsqrtd.re hk⟩,
    ⟨k.im,by simpa [z,Zsqrtd.im_mul] using congrArg Zsqrtd.im hk⟩⟩

def inertScaleEquiv (a p : ℕ) (hp : p.Prime) (hr : p%4 = 3) :
    Rep a ≃ Rep (a*p^2) where
  toFun z := ⟨((p:ℤ)*z.val.1,(p:ℤ)*z.val.2),by
    change ((p:ℤ)*z.val.1)^2+((p:ℤ)*z.val.2)^2 = _
    push_cast; linear_combination (p:ℤ)^2 * z.property⟩
  invFun z := ⟨(z.val.1/p,z.val.2/p),by
    obtain ⟨h₁,h₂⟩ := inert_divides hp hr (s := z.val.1) (t := z.val.2)
      (by rw [z.property]; exact ⟨(a:ℤ)*p,by push_cast; ring⟩)
    obtain ⟨s,hs⟩ := h₁
    obtain ⟨t,ht⟩ := h₂
    have hh := z.property
    change (z.val.1/(p:ℤ))^2 + (z.val.2/(p:ℤ))^2 = _
    have hpn : (p:ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
    rw [hs,ht,Int.mul_ediv_cancel_left _ hpn,Int.mul_ediv_cancel_left _ hpn]
    rw [hs,ht] at hh
    push_cast at hh
    apply mul_right_cancel₀ (pow_ne_zero 2 hpn)
    linear_combination hh⟩
  left_inv z := by
    apply Subtype.ext; apply Prod.ext <;> exact Int.mul_ediv_cancel_left _ (by exact_mod_cast hp.ne_zero)
  right_inv z := by
    obtain ⟨h₁,h₂⟩ := inert_divides hp hr (s := z.val.1) (t := z.val.2)
      (by rw [z.property]; exact ⟨(a:ℤ)*p,by push_cast; ring⟩)
    exact Subtype.ext (Prod.ext (Int.mul_ediv_cancel' h₁) (Int.mul_ediv_cancel' h₂))

theorem inert_jump (a p : ℕ) (hp : p.Prime) (hr : p%4 = 3) : r₂ (a*p^2) = r₂ a :=
  Nat.card_congr (inertScaleEquiv a p hp hr).symm

end CommonPrime
