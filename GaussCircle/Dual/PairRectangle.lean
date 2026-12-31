module

public import GaussCircle.Dual.PairWindow
public import GaussCircle.Dual.PairFourier

/-! The rectangle of [C, (4.9)]. A triple consists of the winding n,
positive displacement k, and starting harmonic h. We enumerate all candidate
integer shifts w and first denominators q, including both orientations. -/
set_option maxHeartbeats 1400000
@[expose] public noncomputable section
namespace GaussCircle.Dual.Pair
open Real Finset

abbrev Triple := ℤ × ℤ × ℕ

def windowBox (z K : ℝ) (H : ℕ) : Finset Triple :=
  ((Ioc (0:ℤ) ⌊10^12*z⌋).filter (fun n : ℤ => z/10^6 ≤ (n:ℝ))) ×ˢ
    (((Ioc (0:ℤ) ⌊2*K⌋).filter (fun k : ℤ => K ≤ (k:ℝ))) ×ˢ Ico H (2*H))

def predicted (T : ℝ) (a : Triple) := predictedShift T a.2.1 a.1 a.2.2

def shifts (T v r : ℝ) (H : ℕ) (a : Triple) :=
  Cubic.near (predicted T a) (shiftConst * ((H:ℝ)*v^2/r))

def centerQ (a : Triple) (w : ℤ) :=
  (a.2.1:ℝ) / ((((a.2.2:ℝ)+w)/a.2.2)^(1/9:ℝ)-1)

def makePair (a : Triple) (w q : ℤ) : OrderedPair :=
  ((a.2.2,q.toNat),(((a.2.2:ℤ)+w).toNat,(q+a.2.1).toNat))

def candidates (U v r : ℝ) (a : Triple) (w : ℤ) :=
  let F := (Cubic.near (centerQ a w) (8*U*(10^5*v)/r)).image (makePair a w)
  F ∪ F.image Prod.swap

variable {T ρ U r z K v : ℝ} {H J : ℕ} {s t : ℕ × ℕ}

theorem windowBox_card (hz : 0 < z) (hk : 0 < K) (H : ℕ) :
    ((windowBox z K H).card:ℝ) ≤ (2*10^12)*z*K*H := by
  have bound (x : ℝ) (hx : 0 ≤ x) (p : ℤ → Prop) [DecidablePred p] :
      (((Ioc (0:ℤ) ⌊x⌋).filter p).card:ℝ) ≤ x := by
    apply (Nat.cast_le.mpr (card_filter_le _ _)).trans
    rw [Int.card_Ioc,sub_zero,← Int.cast_natCast,Int.toNat_of_nonneg (Int.floor_nonneg.mpr hx)]
    exact Int.floor_le x
  rw [windowBox,card_product,card_product,Nat.card_Ico,show 2*H-H = H by omega]
  push_cast
  apply (mul_le_mul (bound _ (by positivity) _)
    (mul_le_mul_of_nonneg_right (bound _ (by positivity) _) (Nat.cast_nonneg H))
    (by positivity) (by positivity)).trans_eq
  ring

theorem Oriented.locate {n : ℤ}
    (o : Oriented T ρ U r H J s t (displacement (s,t)) n) :
    ∃ a ∈ windowBox (Z ρ U r) (U*r) H,
      ∃ w ∈ shifts T (width ρ U J 5) r H a, (s,t) ∈ candidates U (width ρ U J 5) r a w := by
  let k := displacement (s,t)
  let a : Triple := (n,k,s.1)
  let w := harmonicShift (s,t)
  have up := o.R.u
  have rp := o.pos
  have hp := o.R.rho
  have kl : U*r ≤ (k:ℝ) := (mul_comm ..).le.trans o.lo
  have ku : (k:ℝ) ≤ 2*(U*r) := o.hi.le.trans_eq (by ring)
  obtain ⟨nl,nu⟩ := o.winding_range
  have np : 0 < n := by exact_mod_cast (show 0 < Z ρ U r/10^6 by unfold Z; positivity).trans_le nl
  have kp : 0 < k := by exact_mod_cast (mul_pos up rp).trans_le kl
  have hs : s.1 ∈ Ico H (2*H) := (mem_product.mp o.start).1
  have ha : a ∈ windowBox (Z ρ U r) (U*r) H := mem_product.mpr
    ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨np,Int.le_floor.mpr nu⟩,nl⟩,mem_product.mpr
      ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨kp,Int.le_floor.mpr ku⟩,kl⟩,hs⟩⟩
  have hw : (w:ℝ) = (t.1:ℝ)-s.1 := by simp [w,harmonicShift]
  refine ⟨a,ha,w,Cubic.mem_near.mpr ?_,mem_union.mpr (.inl (mem_image.mpr ⟨s.2,?_,?_⟩))⟩
  · rw [hw]
    exact o.harmonic
  · rw [Cubic.mem_near,Int.cast_natCast]
    have e : centerQ a w = (k:ℝ)/(primeRoot s t-1) := by
      simp only [centerQ,a,hw,add_sub_cancel,primeRoot]
    rw [e]
    exact o.denominator.2
  · simp [makePair,a,w,k,harmonicShift,displacement]

theorem candidates_swap {a : Triple} {w : ℤ}
    (h : (s,t) ∈ candidates U v r a w) : (t,s) ∈ candidates U v r a w := by
  rcases mem_union.mp h with h | h
  · exact mem_union.mpr (.inr (mem_image.mpr ⟨(s,t),h,rfl⟩))
  · obtain ⟨⟨s',t'⟩,hm,he⟩ := mem_image.mp h
    cases he
    exact mem_union.mpr (.inl hm)

theorem candidates_card (up : 0 < U) (vp : 0 < v) (rp : 0 < r)
    (h : 1 ≤ 128000*(U*v/r)) (a : Triple) (w : ℤ) :
    ((candidates U v r a w).card:ℝ) ≤ 4000000*(U*v/r) := by
  let F := Cubic.near (centerQ a w) (8*U*(10^5*v)/r)
  have le : (candidates U v r a w).card ≤ F.card+F.card :=
    (card_union_le ..).trans (Nat.add_le_add card_image_le (card_image_le.trans card_image_le))
  apply (Nat.cast_le.mpr le).trans
  rw [Nat.cast_add]
  have hb : (F.card:ℝ) ≤ 1+1600000*(U*v/r) :=
    (Cubic.count_near _ (by positivity : 0 ≤ 8*U*(10^5*v)/r)).trans_eq (by ring)
  linarith only [hb,h,show 0 < U*v/r by positivity]

end GaussCircle.Dual.Pair
