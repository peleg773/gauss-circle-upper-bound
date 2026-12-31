/-
Adapted from Marcin Bartosiak's gauss-circle-23-74 (Apache-2.0).
Modified imports, namespaces and statements. See PairProvenance.md.
-/
module

public import GaussCircle.Dual.PairDivisor

set_option maxHeartbeats 1000000
@[expose] public noncomputable section
namespace GaussCircle.Dual.Pair
open Finset

abbrev OrderedPair := (ℕ × ℕ) × (ℕ × ℕ)

def displacement (z : OrderedPair) : ℤ := (z.2.2:ℤ)-z.1.2
def harmonicShift (z : OrderedPair) : ℤ := (z.2.1:ℤ)-z.1.1
def remainder (z : OrderedPair) : ℤ := (z.1.2:ℤ)*harmonicShift z-7*(z.1.1:ℤ)*displacement z
def key (z : OrderedPair) := (z.1.1,displacement z,remainder z)

open scoped Classical in
def ordered (J : ℕ) (T ω : ℝ) (Ω : Finset (ℕ × ℕ)) : Finset OrderedPair :=
  (Ω ×ˢ Ω).filter fun z => closePair J (coeffs T ω z.1) (coeffs T ω z.2)

theorem ordered_card (J : ℕ) (T ω : ℝ) (Ω : Finset (ℕ × ℕ)) :
    (ordered J T ω Ω).card = pairs J T ω Ω := by
  classical
  unfold ordered pairs Sieve.pairCount
  rw [card_filter, sum_product]
  simp only [card_filter, ← Finset.attach_eq_univ]
  let F (s t : ℕ × ℕ) : ℕ := if closePair J (coeffs T ω s) (coeffs T ω t) then 1 else 0
  rw [← sum_attach Ω (fun s => ∑ t ∈ Ω, F s t)]
  apply sum_congr rfl
  intro s _
  exact (sum_attach Ω (F s.val)).symm

def noTurn (J : ℕ) (T ω : ℝ) (z : OrderedPair) : Prop :=
  |coeffs T ω z.1 3 - coeffs T ω z.2 3| ≤ ((J : ℝ)^4)⁻¹

open scoped Classical in
def zero (J : ℕ) (T ω : ℝ) (Ω : Finset (ℕ × ℕ)) :=
  (ordered J T ω Ω).filter (noTurn J T ω)

open scoped Classical in
def nonzero (J : ℕ) (T ω : ℝ) (Ω : Finset (ℕ × ℕ)) :=
  (ordered J T ω Ω).filter fun z => ¬ noTurn J T ω z

theorem split (J : ℕ) (T ω : ℝ) (Ω : Finset (ℕ × ℕ)) :
    pairs J T ω Ω = (zero J T ω Ω).card + (nonzero J T ω Ω).card := by
  classical
  rw [← ordered_card]
  exact (card_filter_add_card_filter_not (noTurn J T ω)).symm

/-- A nonempty fiber has a fixed signed product q(j'−j), bounded using its
own two sites. The estimate is uniform even when the product is negative. -/
theorem fiber_bound {H : ℕ} {U T ε K : ℝ}
    (up : 0 < U) (hu : (H:ℝ)*U ≤ T) (tp : 0 < T) (he : 0 < ε) (kp : 0 ≤ K)
    (divs : ∀ n : ℕ, n ≠ 0 → (n.divisors.card:ℝ) ≤ K*(n:ℝ)^ε)
    (S : Finset OrderedPair) (p : ℕ × ℤ × ℤ)
    (inside : ∀ z ∈ S, z ∈ sites H (band U) ×ˢ sites H (band U) ∧
      harmonicShift z ≠ 0 ∧ key z = p) :
    (S.card:ℝ) ≤ K*2^ε*T^ε := by
  classical
  let N := 7*(p.1:ℤ)*p.2.1+p.2.2
  have props (z) (hz : z ∈ S) : (0:ℤ) < z.1.2 ∧ z.1.1=p.1 ∧ displacement z=p.2.1 ∧
      harmonicShift z ≠ 0 ∧ (z.1.2:ℤ)*harmonicShift z=N := by
    obtain ⟨mem,nz,eq⟩ := inside z hz
    have pos := band_pos up _ (mem_product.mp (mem_product.mp mem).1).2
    subst p
    refine ⟨by exact_mod_cast pos,rfl,rfl,nz,?_⟩
    dsimp only [N,key,remainder]
    ring
  have card : S.card ≤ N.natAbs.divisors.card := by
    apply card_le_card_of_injOn (fun z : OrderedPair => z.1.2)
    · intro z hz
      obtain ⟨qpos,_,_,nz,eq⟩ := props z hz
      have neq : N ≠ 0 := eq ▸ mul_ne_zero qpos.ne' nz
      have divides : (z.1.2:ℤ) ∣ N := ⟨harmonicShift z,eq.symm⟩
      exact Nat.mem_divisors.mpr ⟨by simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr divides, Int.natAbs_ne_zero.mpr neq⟩
    · intro z hz t ht same
      obtain ⟨qp,hz₀,kz,_,zeq⟩ := props z hz
      obtain ⟨_,ht₀,kt,_,teq⟩ := props t ht
      change z.1.2=t.1.2 at same
      rw [← same] at teq
      have diff := mul_left_cancel₀ qp.ne' (zeq.trans teq.symm)
      dsimp only [harmonicShift] at diff
      dsimp only [displacement] at kz kt
      exact Prod.ext (Prod.ext (hz₀.trans ht₀.symm) same) (Prod.ext (by omega) (by omega))
  by_cases ne : S.Nonempty
  · obtain ⟨z,hz⟩ := ne
    obtain ⟨qp,_,_,nz,eq⟩ := props z hz
    have neq : N ≠ 0 := eq ▸ mul_ne_zero qp.ne' nz
    obtain ⟨s,t⟩ := mem_product.mp (inside z hz).1
    obtain ⟨sh,sq⟩ := mem_product.mp s
    have th := (mem_product.mp t).1
    have wd : |harmonicShift z| ≤ (H:ℤ) := by
      obtain ⟨l₁,u₁⟩ := mem_Ico.mp sh
      obtain ⟨l₂,u₂⟩ := mem_Ico.mp th
      dsimp only [harmonicShift]; rw [abs_le]; omega
    have wd' : |(harmonicShift z:ℝ)| ≤ H := by exact_mod_cast wd
    have cap : (N.natAbs:ℝ) ≤ 2*T := by
      rw [Nat.cast_natAbs,Int.cast_abs,← eq,Int.cast_mul,abs_mul,Int.cast_natCast,
        abs_of_nonneg (Nat.cast_nonneg _)]
      exact (mul_le_mul (band_bounds up sq).2 wd' (abs_nonneg _) (by positivity)).trans
        (by linarith only [hu])
    apply ((Nat.cast_le.mpr card).trans (divs _ (Int.natAbs_ne_zero.mpr neq))).trans
    rw [mul_assoc, ← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) tp.le]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) cap he.le) kp
  · rw [not_nonempty_iff_eq_empty.mp ne, card_empty, Nat.cast_zero]
    positivity

/-- The strict exclusion of zero in the displacement count removes
    the additive one even when the real cutoff lies below one. -/
theorem signed_integer_widths (x : ℝ) (hx : 0 ≤ x) :
    let m := ⌊x⌋
    (((Icc (-m) m).erase 0).card:ℝ) ≤ 2*x ∧ ((Icc (-m) m).card:ℝ) ≤ 1+2*x := by
  intro m
  have mn : 0 ≤ m := Int.floor_nonneg.mpr hx
  have mem : (0:ℤ) ∈ Icc (-m) m := mem_Icc.mpr ⟨by omega,mn⟩
  have count : ((Icc (-m) m).card:ℝ) = 2*(m:ℝ)+1 := by
    rw [Int.card_Icc]
    exact_mod_cast (show (((m+1-(-m)).toNat:ℤ))=2*m+1 by omega)
  have erase := card_erase_add_one mem
  have total : (((Icc (-m) m).erase 0).card:ℝ)+1 = ((Icc (-m) m).card:ℝ) := by exact_mod_cast erase
  have fl : (m:ℝ) ≤ x := Int.floor_le x
  constructor <;> linarith

/-- The diagonal and the divisor fibers with both shifts nonzero. -/
theorem count_widths {ε : ℝ} (he : 0 < ε) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ {H J : ℕ} {U T ω X V : ℝ},
    0 < U → (H:ℝ)*U ≤ T → 0 < T → 0 ≤ X → 0 ≤ V →
    (∀ z ∈ zero J T ω (sites H (band U)), z.1 ≠ z.2 →
      harmonicShift z ≠ 0 ∧ displacement z ≠ 0 ∧
      |(displacement z:ℝ)| ≤ X ∧ |(remainder z:ℝ)| ≤ V) →
    ((zero J T ω (sites H (band U))).card:ℝ) ≤ (sites H (band U)).card+
      (H:ℝ)*(2*X)*(1+2*V)*(K*T^ε) := by
  classical
  obtain ⟨C,cp,divs⟩ := divisor_subpower he
  refine ⟨C*2^ε,by positivity,?_⟩
  intro H J U T ω X V up hu tp hx hv loc
  let Z := zero J T ω (sites H (band U))
  let off := Z.filter (fun z => z.1 ≠ z.2)
  let ks := (Icc (-⌊X⌋) ⌊X⌋).erase 0
  let ds := Icc (-⌊V⌋) ⌊V⌋
  let keys := Ico H (2*H) ×ˢ (ks ×ˢ ds)
  have box {z : ℤ} {V : ℝ} (h : |(z:ℝ)| ≤ V) : z ∈ Icc (-⌊V⌋) ⌊V⌋ := by
    have a := abs_le.mp h
    have low : -z ≤ ⌊V⌋ := Int.le_floor.mpr (by push_cast; linarith only [a.1])
    exact mem_Icc.mpr ⟨by omega,Int.le_floor.mpr a.2⟩
  have original (z) (hz : z ∈ Z) : z ∈ sites H (band U) ×ˢ sites H (band U) :=
    (mem_filter.mp (mem_filter.mp hz).1).1
  have diag : (Z.filter (fun z => z.1 = z.2)).card ≤ (sites H (band U)).card := by
    apply card_le_card_of_injOn Prod.fst
      (fun z hz => (mem_product.mp (original z (mem_filter.mp hz).1)).1)
    intro z hz t ht eq
    exact Prod.ext eq ((mem_filter.mp hz).2.symm.trans (eq.trans (mem_filter.mp ht).2))
  have inside (z) (hz : z ∈ off) : key z ∈ keys := by
    obtain ⟨mem,ne⟩ := mem_filter.mp hz
    obtain ⟨_,hk,wx,vd⟩ := loc z mem ne
    exact mem_product.mpr ⟨(mem_product.mp (mem_product.mp (original z mem)).1).1,
      mem_product.mpr ⟨mem_erase.mpr ⟨hk,box wx⟩,box vd⟩⟩
  have part := sum_fiberwise_of_maps_to (s := off) (t := keys) inside (fun _ => (1:ℝ))
  simp only [sum_const,nsmul_eq_mul,mul_one] at part
  have counted : (off.card:ℝ) ≤ keys.card*(C*2^ε*T^ε) := by
    rw [← part,← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro p _
    apply fiber_bound up hu tp he cp divs _ p
    intro z hz
    obtain ⟨a,eq⟩ := mem_filter.mp hz
    obtain ⟨mem,ne⟩ := mem_filter.mp a
    exact ⟨original z mem,(loc z mem ne).1,eq⟩
  have split := Z.card_filter_add_card_filter_not (fun z => z.1=z.2)
  change _+off.card=Z.card at split
  change (Z.card:ℝ) ≤ _
  rw [← split,Nat.cast_add]
  apply add_le_add (Nat.cast_le.mpr diag)
  apply counted.trans
  have kb : (ks.card:ℝ) ≤ 2*X := (signed_integer_widths X hx).1
  have db : (ds.card:ℝ) ≤ 1+2*V := (signed_integer_widths V hv).2
  simp only [keys,card_product,Nat.card_Ico,show 2*H-H=H by omega,Nat.cast_mul]
  rw [← mul_assoc (H:ℝ) (ks.card:ℝ)]
  gcongr

end GaussCircle.Dual.Pair
