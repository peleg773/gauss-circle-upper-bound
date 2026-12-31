module

public import GaussCircle.ArcRowTransform

/-! Split each support in the page 23 maximum into consecutive rows.
The bins in k are fixed independently of all three interval cuts. -/
set_option maxHeartbeats 1300000
@[expose] public noncomputable section
namespace GaussCircle.Arc.Third
open Real Finset VanDerCorput

def label (K c : ℝ) (p : ℤ × ℤ) : ℤ × ℤ := (⌊(p.1:ℝ)/(K/c)⌋,p.2)
def labels (L c : ℝ) := Icc 1 ⌊c^2⌋ ×ˢ Icc 1 ⌊c*L⌋
def sites (K L c : ℝ) (J : Cuts) (r : ℤ × ℤ) :=
  (support K L c J).filter fun p => label K c p = r
def rowSet (K L c : ℝ) (J : Cuts) (r : ℤ × ℤ) :=
  (sites K L c J r).image Prod.fst

variable {K L c : ℝ} {J : Cuts} {r : ℤ × ℤ} {m : ℤ}

private theorem card {x : ℝ} (hx : 0 ≤ x) : ((Icc (1:ℤ) ⌊x⌋).card:ℝ) ≤ x := by
  have hp := Int.floor_nonneg.mpr hx
  rw [Int.card_Icc,add_sub_cancel_right,← Int.cast_natCast,Int.toNat_of_nonneg hp]
  exact Int.floor_le _

theorem labels_card (lp : 0 < L) (cp : 0 < c) : ((labels L c).card:ℝ) ≤ c^3*L := by
  rw [labels,card_product,Nat.cast_mul]
  exact (mul_le_mul (card (sq_nonneg c)) (card (mul_pos cp lp).le)
    (by positivity) (by positivity)).trans_eq (by ring)

theorem maps (kp : 0 < K) (lp : 0 < L) (cp : 0 < c) {p : ℤ × ℤ}
    (h : p ∈ support K L c J) : label K c p ∈ labels L c := by
  obtain ⟨⟨kl,ku⟩,ll,lu⟩ := (mem_support.mp h).1
  have hp : 0 < p.2 := by exact_mod_cast ((div_pos lp cp).trans_le ll)
  rw [label,labels,mem_product,mem_Icc,mem_Icc,Int.le_floor,Int.cast_one]
  refine ⟨⟨(one_le_div (by positivity)).mpr kl,Int.floor_mono ?_⟩,hp,Int.le_floor.mpr lu⟩
  rw [div_le_iff₀ (by positivity),show c^2*(K/c) = c*K by field_simp]
  exact ku

theorem mem_row : m ∈ rowSet K L c J r ↔
    (m,r.2) ∈ support K L c J ∧ ⌊(m:ℝ)/(K/c)⌋ = r.1 := by
  rw [rowSet,mem_image]
  constructor
  · rintro ⟨⟨i,j⟩,h,ei⟩
    obtain ⟨hi,he⟩ := Finset.mem_filter.mp h
    have ej : j = r.2 := congrArg Prod.snd he
    change i = m at ei
    subst i j
    exact ⟨hi,congrArg Prod.fst he⟩
  · rintro ⟨h,e⟩
    exact ⟨(m,r.2),Finset.mem_filter.mpr ⟨h,Prod.ext e rfl⟩,rfl⟩

theorem consecutive (kp : 0 < K) (lp : 0 < L) (cp : 0 < c) :
    Consecutive (rowSet K L c J r) := by
  intro i j k hi hk hij hjk
  have ij : (i:ℝ) ≤ j := by exact_mod_cast hij
  have jk : (j:ℝ) ≤ k := by exact_mod_cast hjk
  rw [mem_row, mem_support] at hi hk ⊢
  obtain ⟨⟨⟨⟨h₁,_⟩,hl⟩,hi',hy,hu⟩,ei⟩ := hi
  obtain ⟨⟨⟨⟨_,h₂⟩,_⟩,hk',_,hv⟩,ek⟩ := hk
  have ip : 0 < (i:ℝ) := (div_pos kp cp).trans_le h₁
  have rp : 0 < (r.2:ℝ) := (div_pos lp cp).trans_le hl.1
  have mp {p q : ℤ} (hp : 0 < (p:ℝ)) (h : (p:ℝ) ≤ q) :
      (r.2:ℝ)/√q ≤ (r.2:ℝ)/√p :=
    div_le_div_of_nonneg_left rp.le (by positivity) (sqrt_le_sqrt h)
  refine ⟨⟨⟨⟨h₁.trans ij,jk.trans h₂⟩,hl⟩,J.1.property.out hi' hk' ⟨ij,jk⟩,hy,
    J.2.2.property.out hv hu ⟨mp (ip.trans_le ij) jk,mp ip ij⟩⟩,?_⟩
  exact le_antisymm ((Int.floor_mono (div_le_div_of_nonneg_right jk (by positivity :
    0 ≤ K/c))).trans_eq ek) (ei ▸ Int.floor_mono (div_le_div_of_nonneg_right ij (by positivity : 0 ≤ K/c)))

theorem dyadic (kp : 0 < K) (cp : 0 < c) {i j : ℤ}
    (hi : i ∈ rowSet K L c J r) (hj : j ∈ rowSet K L c J r) : (j:ℝ) ≤ 2*i := by
  obtain ⟨si,ei⟩ := mem_row.mp hi
  have lo := (mem_support.mp si).1.1.1
  have h := Int.lt_floor_add_one ((j:ℝ)/(K/c))
  rw [(mem_row.mp hj).2,← ei] at h
  have p := div_pos kp cp
  have up := (Int.floor_le ((i:ℝ)/(K/c)))
  rw [div_lt_iff₀ p,add_mul,one_mul] at h
  linarith only [lo,h,(le_div_iff₀ p).mp up]

theorem prefix_rows (K L c : ℝ) (J : Cuts) (kp : 0 < K) (lp : 0 < L) (cp : 0 < c)
    (v α u ω : ℝ) :
    prefixSum K L 0 (support K L c J) (physical v α u ω) =
      ∑ r ∈ labels L c, ∑ k ∈ rowSet K L c J r, e (thirdPhase r.2 α u (-v) ω k) := by
  unfold prefixSum
  simp only [coeff_zero,Complex.ofReal_one,one_mul]
  rw [← sum_fiberwise_of_maps_to (g:=label K c) (s:=support K L c J) (t:=labels L c)
    (fun _ h => maps kp lp cp h)]
  apply sum_congr rfl
  intro r _
  symm
  refine sum_bij (fun k _ => (k,r.2)) (fun k h => mem_filter.mpr
    ⟨(mem_row.mp h).1,Prod.ext (mem_row.mp h).2 rfl⟩)
    (fun _ _ _ _ e => (Prod.mk.inj e).1) ?_ ?_
  · rintro ⟨i,j⟩ h
    have he := (mem_filter.mp h).2
    have ej : j = r.2 := congrArg Prod.snd he
    subst j
    exact ⟨i,mem_row.mpr ⟨(mem_filter.mp h).1,congrArg Prod.fst he⟩,rfl⟩
  · intro k _
    rw [physical_phase]

end GaussCircle.Arc.Third
