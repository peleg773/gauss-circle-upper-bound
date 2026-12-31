module

public import GaussCircle.SampleData
public import GaussCircle.ArcPopulation

/-! At the scales of (48) the rounding loss in the cell count is uniform,
including the logarithmic retreat on the second branch. -/
set_option maxHeartbeats 1400000
@[expose] public noncomputable section
namespace GaussCircle.Sampling
open Real

variable {T p m u c k N R K L W : ℝ}

theorem ratio_N (ht : 4 ≤ T) (hc : 2 ≤ c) (hi : p ≤ 29/42)
    (hu : p+u ≤ 5/7) (s : Scales T p m u c k N R K L) :
    T^(h p m) ≤ 100*c*N := by
  have tp : 0 < T := by linarith
  have hb : 1 ≤ T := by linarith
  have cp : 0 < c := by linarith
  have hr := Scales.retreat_ge ht u
  have rp := zero_lt_one.trans_le hr
  have hret : retreat T u ≤ 100*T^(1/100:ℝ) := by
    unfold retreat
    split
    · linarith only [Real.one_le_rpow hb (by norm_num : (0:ℝ) ≤ 1/100)]
    · linarith only [Real.log_le_rpow_div tp.le (by norm_num : (0:ℝ) < 1/100)]
  have he : T^(h p m)*T^(1/100:ℝ) ≤ T^(n p m u) := by
    rw [← Real.rpow_add tp]
    apply Real.rpow_le_rpow_of_exponent_le hb
    unfold h n
    linarith
  apply le_trans _ (mul_le_mul_of_nonneg_left s.dissection.1
    (by positivity : 0 ≤ 100*c))
  rw [← mul_div_assoc, le_div_iff₀ cp]
  field_simp
  linarith only [he,mul_le_mul_of_nonneg_left hret (by positivity : 0 ≤ T^(h p m))]

def floorLoss (c : ℝ) := 100*c^5

theorem lower_lengths (ht : 4 ≤ T) (hc : 2 ≤ c) (hi : p ≤ 29/42)
    (hu : p+u ≤ 5/7) (s : Scales T p m u c k N R K L) :
    ∀ i, 1 ≤ floorLoss c * Arc.Grid.lengths K L (T^k) i := by
  let t := T^k
  let H := T^(h p m)
  have tp : 0 < T := by linarith
  have hp : 0 < H := Real.rpow_pos_of_pos tp _
  have ht' : 1 ≤ t := Real.one_le_rpow (by linarith) s.k_nonneg
  have tpos := zero_lt_one.trans_le ht'
  have cp : 0 < c := by linarith
  have rp := s.r_pos
  have np := s.n_pos
  have kp := s.k_pos
  have lp := s.l_pos
  have hden : t*R ≤ c*H := by
    have h := s.denom
    rw [← mul_div_assoc] at h
    exact (le_div_iff₀ rp).mp h
  have hl : 1 ≤ c^2*(L/t^2) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right s.vertical.1 (sq_nonneg t)) (sq_nonneg c))
    change 1 ≤ c^2*(H*t/R/c/t^2)
    field_simp
    linarith only [hden]
  have hk : 1 ≤ 100*c^3*K := by
    have h₀ : R ≤ c*H := (le_mul_of_one_le_left rp.le ht').trans hden
    have h₁ : H ≤ 100*c*N := ratio_N ht hc hi hu s
    have h₂ := h₀.trans (mul_le_mul_of_nonneg_left h₁ cp.le)
    apply le_trans _ (mul_le_mul_of_nonneg_left s.horizontal.1
      (by positivity : 0 ≤ 100*c^3))
    change 1 ≤ 100*c^3*(N*t/R/c)
    field_simp
    linarith only [h₂,le_mul_of_one_le_right (by positivity : 0 ≤ c^2*N) ht']
  have hl' := hl.trans (mul_le_mul_of_nonneg_left
    (div_le_self lp.le (one_le_pow₀ ht')) (sq_nonneg c))
  have hbig : c^2 ≤ floorLoss c := by
    unfold floorLoss
    exact (pow_le_pow_right₀ (by linarith : 1 ≤ c) (by decide : 2 ≤ 5)).trans
      (le_mul_of_one_le_left (by positivity) (by norm_num))
  intro i
  fin_cases i
  · change 1 ≤ floorLoss c * (K*L)
    exact (one_le_mul_of_one_le_of_one_le hk hl').trans_eq (by unfold floorLoss; ring)
  · change 1 ≤ floorLoss c * L
    exact hl'.trans (mul_le_mul_of_nonneg_right hbig lp.le)
  · change 1 ≤ floorLoss c * (K*(L/t^2))
    exact (one_le_mul_of_one_le_of_one_le hk hl).trans_eq (by unfold floorLoss; ring)
  · change 1 ≤ floorLoss c * (L/t^2)
    exact hl.trans (mul_le_mul_of_nonneg_right hbig (by positivity))

def gridLoss (W c : ℝ) := (16*W+floorLoss c)^4*c^6

theorem obtain_cells (ht : 4 ≤ T) (hc : 2 ≤ c) (hw : 2 ≤ W) (hi : p ≤ 29/42)
    (hu : p+u ≤ 5/7) (s : Scales T p m u c k N R K L) :
    ∃ (P : ℕ) (C : Arc.Cells (Fin P) K (T^k) W), Arc.Rectangular C L ∧
      (P:ℝ) ≤ gridLoss W c * volume (T^(h p m)) N R (T^k*R) := by
  have tp : 0 < T := by linarith
  have cp : 0 < c := by linarith
  have rp := s.r_pos
  have np := s.n_pos
  have kp := s.k_pos
  have lp := s.l_pos
  have hb : 0 < floorLoss c := by unfold floorLoss; positivity
  obtain ⟨P,C,hr,hcount⟩ := Arc.Grid.exists_grid kp lp (by positivity) hw hb
    (lower_lengths ht hc hi hu s)
  refine ⟨P,C,hr,hcount.trans ?_⟩
  have ha := s.horizontal.2
  have hv := s.vertical.2
  unfold gridLoss volume
  calc
    _ ≤ (16*W+floorLoss c)^4*((c*(N*T^k/R))^2*(c*(T^(h p m)*T^k/R))^4/(T^k)^4) := by
      gcongr
    _ = _ := by field_simp

end GaussCircle.Sampling
