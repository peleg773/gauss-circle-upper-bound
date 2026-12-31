module

public import GaussCircle.ArcPatchSmall

/-! Constant-symbol patches for the subdivision of the angular variable.
The radial and slope conditions alone determine the sites. -/
set_option maxHeartbeats 1400000
@[expose] public noncomputable section
namespace GaussCircle.Arc.Horizontal.Patch
open Sampling Real Set MeasureTheory

/-- Filtering the integer square of radius ⌈K T²⌉ preserves every admissible
site and supplies both the height bound and the population bound. -/
private theorem chart_square {K T : ℝ} (hk : 0 < K) (ht : 4 ≤ T) (f : Site → Prop)
    (h : ∀ p, f p → |(p.1:ℝ)| ≤ K*T^2 ∧ |(p.2:ℝ)| ≤ K*T^2) :
    ∃ (S : Finset Site) (N : ℕ), (∀ p, p ∈ S ↔ f p) ∧ 1 ≤ N ∧ bounded S N ∧
      (N:ℝ) ≤ (K+1)*T^2 ∧ (S.card:ℝ) ≤ (2*K+3)^2*T^4 := by
  classical
  have tp : 0 < T := by linarith
  have t2 : 1 ≤ T^2 := one_le_pow₀ (by linarith)
  let N := ⌈K*T^2⌉₊
  let I := Finset.Icc (-(N:ℤ)) (N:ℤ)
  have mem (z : ℤ) : z ∈ I ↔ |z| ≤ (N:ℤ) := by
    unfold I
    rw [Finset.mem_Icc, abs_le]
  have inside (z : ℤ) (hz : |(z:ℝ)| ≤ K*T^2) : z ∈ I := by
    apply (mem z).mpr
    exact_mod_cast hz.trans (Nat.le_ceil _)
  have height : (N:ℝ) ≤ (K+1)*T^2 := by
    unfold N
    linarith only [Nat.ceil_lt_add_one (by positivity : 0 ≤ K*T^2), t2]
  refine ⟨(I ×ˢ I).filter f, N, ?_, Nat.ceil_pos.mpr (by positivity), ?_, height, ?_⟩
  · intro p
    rw [Finset.mem_filter, Finset.mem_product]
    exact ⟨fun hp => hp.2, fun hp =>
      ⟨⟨inside _ (h p hp).1, inside _ (h p hp).2⟩, hp⟩⟩
  · intro p hp
    obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
    exact ⟨(mem _).mp h₁, (mem _).mp h₂⟩
  · have card : I.card = 2*N+1 := by
      unfold I
      rw [Int.card_Icc]
      omega
    have side : (I.card:ℝ) ≤ (2*K+3)*T^2 := by
      rw [card]
      push_cast
      linarith only [height,t2]
    apply (Nat.cast_le (α:=ℝ) |>.mpr (Finset.card_filter_le _ _)).trans
    rw [Finset.card_product, Nat.cast_mul, ← sq]
    exact (pow_le_pow_left₀ (Nat.cast_nonneg _) side 2).trans_eq (by ring)

/-- The radial restriction bounds the second coordinate. The slope
restriction then costs at most a factor of 1 + 2 C² for the first. -/
private theorem chart_bounds {C c T W t L a : ℝ} (cp : 0 < C) (cp' : 0 < c)
    (wp : 0 < W) (wt : W ≤ T) (lo : 1 ≤ t) (hi : t ≤ c*W)
    (hl : comparable c L (W*t)) (ha : a ∈ Icc (0:ℝ) 1)
    (p : Site) (hp : 0 < p.2 ∧ (p.2:ℝ)/L ∈ Icc (1/C) C ∧
      ((p.1:ℝ)/p.2-a)/t^(-2:ℤ) ∈ Icc (1/(2*C^2)) (2*C^2)) :
    |(p.1:ℝ)| ≤ (1+2*C^2)*(C*c^2)*T^2 ∧ |(p.2:ℝ)| ≤ (1+2*C^2)*(C*c^2)*T^2 := by
  obtain ⟨pos,rad,sl⟩ := hp
  have pp : 0 < (p.2:ℝ) := Int.cast_pos.mpr pos
  have tp : 0 < t := by linarith
  have lp := (show 0 < W*t/c by positivity).trans_le hl.1
  have radial : (p.2:ℝ) ≤ C*c^2*T^2 := by
    calc
      _ ≤ C*L := (div_le_iff₀ lp).mp rad.2
      _ ≤ C*(c*(W*t)) := mul_le_mul_of_nonneg_left hl.2 cp.le
      _ ≤ C*(c*(W*(c*W))) := by gcongr
      _ = C*c^2*W^2 := by ring
      _ ≤ _ := by gcongr
  have dp : 0 < t^(-2:ℤ) := by positivity
  have du : t^(-2:ℤ) ≤ 1 := by
    rw [zpow_neg, zpow_ofNat, ← one_div, div_le_one (by positivity)]
    exact one_le_pow₀ lo
  have slope : |(p.1:ℝ)/p.2| ≤ 1+2*C^2 := by
    have hn := (show 0 ≤ 1/(2*C^2) by positivity).trans sl.1
    have h₁ := (le_div_iff₀ dp).mp hn
    have h₂ := ((div_le_iff₀ dp).mp sl.2).trans
      (mul_le_of_le_one_right (by positivity) du)
    rw [abs_of_nonneg (by linarith only [h₁,ha.1] : 0 ≤ (p.1:ℝ)/p.2)]
    linarith only [h₂,ha.2]
  rw [abs_div, abs_of_pos pp, div_le_iff₀ pp] at slope
  have bound := (mul_le_mul_of_nonneg_left radial
    (by positivity : 0 ≤ 1+2*C^2)).trans_eq (mul_assoc _ _ _).symm
  rw [abs_of_pos pp]
  exact ⟨slope.trans bound, (le_mul_of_one_le_left pp.le (by simp [sq_nonneg])).trans bound⟩

/-- Each angular cell with left endpoint a and width b/t² admits a regular
patch with constant symbol, uniformly in the cell and the physical scales. -/
theorem make_regular (C c : ℝ) (hc : 2 ≤ C) (hc' : 2 ≤ c) :
    ∃ B : ℝ, 2 ≤ B ∧ ∀ T W Y t L : ℝ, 4 ≤ T → 2 ≤ W → W ≤ T → 0 < Y →
      1 ≤ t → t ≤ c*W → comparable c L (W*t) → ∀ a b : ℝ, 0 ≤ a → a+b/t^2 ≤ 1 →
      1/(8*C^2) ≤ b → b ≤ 1/(4*C^2) →
      ∃ P : Patch, P.Regular T W Y t B ∧ P.L = L ∧ P.offset = a ∧
        P.symbol = (fun _ => 1) ∧ P.radial.val = Icc (1/C) C ∧
        P.slopes.val = Icc (1/(2*C^2)) (2*C^2) ∧
        P.low = (Y/(8*C^2*c^2),0) ∧ P.high = (2*C^2*c^2*Y,b) := by
  have cp : 0 < C := by linarith
  have cp' : 0 < c := by linarith
  have C2 : 1 ≤ C^2 := one_le_pow₀ (by linarith)
  have c2 : 1 ≤ c^2 := one_le_pow₀ (by linarith)
  have prod := one_le_mul_of_one_le_of_one_le C2 c2
  let K := (1+2*C^2)*(C*c^2)
  have kp : 0 < K := by unfold K; positivity
  let B := max (8*C^2*c^2) (max (K+1) ((2*K+3)^2))
  have hu : 8*C^2*c^2 ≤ B := le_max_left _ _
  have hs : 8*C^2 ≤ B := (le_mul_of_one_le_right (by positivity) c2).trans hu
  have hC : C ≤ B := by nlinarith only [hc,hs]
  have hB : c ≤ B :=
    (le_self_pow₀ (by linarith : 1 ≤ c) (by decide : (2:ℕ) ≠ 0)).trans
      ((le_mul_of_one_le_left (sq_nonneg c) (by linarith only [C2] : 1 ≤ 8*C^2)).trans hu)
  have hb := hc.trans hC
  have hb₁ : 1 ≤ B := by linarith
  refine ⟨B,hb,?_⟩
  intro T W Y t L hT hw wt yp lo hi hl a b ha he bl bu
  have wp : 0 < W := by linarith
  have tp : 0 < t := by linarith
  have bp := (show 0 < 1/(8*C^2) by positivity).trans_le bl
  have b₁ := bu.trans (div_le_self zero_le_one (by linarith only [C2]))
  have a₁ : a ≤ 1 := (le_add_of_nonneg_right (by positivity : 0 ≤ b/t^2)).trans he
  obtain ⟨S,N,sites,hpos,bounds,height,count⟩ := chart_square kp hT _
    (chart_bounds cp cp' wp wt lo hi hl ⟨ha,a₁⟩)
  let P : Patch := {
    L := L
    offset := a
    δ := t^(-2:ℤ)
    radial := ⟨Icc (1/C) C, ordConnected_Icc⟩
    slopes := ⟨Icc (1/(2*C^2)) (2*C^2), ordConnected_Icc⟩
    low := (Y/(8*C^2*c^2),0)
    high := (2*C^2*c^2*Y,b)
    S := S
    symbol := fun _ => 1
    height := N }
  have lower := div_le_div_of_nonneg_left yp.le (by positivity) hu
  have upper := mul_le_mul_of_nonneg_right
    (show 2*C^2*c^2 ≤ B by linarith only [hu,prod]) yp.le
  refine ⟨P,?_,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  refine ⟨?_,rfl,?_,?_,?_,?_,?_,?_,sites,contDiff_const,?_,hpos,bounds,?_,?_⟩
  · exact ⟨(div_le_div_of_nonneg_left (by positivity) cp' hB).trans hl.1,
      hl.2.trans (mul_le_mul_of_nonneg_right hB (by positivity))⟩
  · exact (abs_of_nonneg ha).le.trans (a₁.trans hb₁)
  · have h₁ : Y/(8*C^2*c^2) ≤ Y := div_le_self yp.le (by linarith only [prod])
    have h₂ := mul_le_mul_of_nonneg_right
      (show 2 ≤ 2*C^2*c^2 by linarith only [prod]) yp.le
    change comparable B (2*C^2*c^2*Y-Y/(8*C^2*c^2)) Y
    exact ⟨by linarith only [lower,h₁,h₂], (sub_le_self _ (by positivity)).trans upper⟩
  · change comparable B (b-0) 1
    rw [sub_zero,comparable,mul_one]
    exact ⟨(div_le_div_of_nonneg_left zero_le_one (by positivity) hs).trans bl,b₁.trans hb₁⟩
  · intro y hy
    have vl : 0 ≤ y.2 := hy.1.2
    have vu : y.2 ≤ b := hy.2.2
    refine ⟨⟨lower.trans hy.1.1,hy.2.1.trans upper⟩,
      (abs_of_nonneg vl).le.trans (vu.trans (b₁.trans hb₁)),?_⟩
    change a+t^(-2:ℤ)*y.2 ∈ Icc (0:ℝ) 1
    rw [zpow_neg,zpow_ofNat,← div_eq_inv_mul]
    exact ⟨by positivity, (add_le_add_right (div_le_div_of_nonneg_right vu
      (sq_nonneg t)) a).trans he⟩
  · intro x hx
    rw [comparable,mul_one]
    exact ⟨(div_le_div_of_nonneg_left zero_le_one cp hC).trans hx.1,hx.2.trans hC⟩
  · intro s hs'
    have sl : 1/(2*C^2) ≤ s := hs'.1
    have su : s ≤ B := hs'.2.trans (by linarith only [C2,hs] : 2*C^2 ≤ B)
    refine ⟨(abs_of_nonneg ((by positivity : 0 ≤ 1/(2*C^2)).trans sl)).le.trans su,?_⟩
    intro y hy
    have vl : 0 ≤ y.2 := hy.1.2
    have vu : y.2 ≤ b := hy.2.2
    rw [comparable,mul_one]
    refine ⟨?_,(sub_le_self s vl).trans su⟩
    apply (div_le_div_of_nonneg_left zero_le_one (by positivity)
      (show 4*C^2 ≤ B by linarith only [C2,hs])).trans
    linarith only [vu,bu,sl,show 1/(2*C^2) = 1/(4*C^2)+1/(4*C^2) by ring]
  · intro n _ x
    change ‖iteratedFDeriv ℝ n (fun _ : ℝ × ℝ => (1:ℂ)) x‖ ≤ 1
    cases n <;> simp [norm_iteratedFDeriv_zero,iteratedFDeriv_succ_const]
  · exact height.trans (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_right _ _)) (sq_nonneg T))
  · exact count.trans (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_right _ _)) (by positivity))

end GaussCircle.Arc.Horizontal.Patch
