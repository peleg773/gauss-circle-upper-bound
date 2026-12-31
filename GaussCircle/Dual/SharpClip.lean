module

public import GaussCircle.SmallHSaddle

@[expose] public noncomputable section
namespace GaussCircle.Dual.Sharp

open SmallH Finset

theorem clip {T : ℝ} (b : Block T) (hn : b.indices.Nonempty) :
    ∃ (a d : ℤ) (g : Block T), a ≤ d ∧ b.indices = Icc a d ∧
      g.interval = Set.Icc (a:ℝ) (d:ℝ) ∧ g.M = b.M ∧ g.H = b.H ∧
      g.harmonics = b.harmonics := by
  let a := b.indices.min' hn
  let d := b.indices.max' hn
  have ha : a ∈ b.indices := b.indices.min'_mem hn
  have hd : d ∈ b.indices := b.indices.max'_mem hn
  let g : Block T := { b with
    interval := Set.Icc (a:ℝ) (d:ℝ)
    connected := Set.ordConnected_Icc
    inside := Set.Icc_subset_Icc (indices_inside b a ha).1 (indices_inside b d hd).2 }
  refine ⟨a, d, g, b.indices.min'_le d hd, ?_, rfl, rfl, rfl, rfl⟩
  ext i
  rw [mem_Icc]
  exact ⟨fun hi => ⟨b.indices.min'_le i hi, b.indices.le_max' i hi⟩,
    fun hi => indices_consecutive b ha hd hi.1 hi.2⟩

theorem frequencies_eq {T X c : ℝ} (b : Block T) {a d : ℤ} (hT : 4 ≤ T) (had : a ≤ d)
    (hg : b.interval = Set.Icc (a:ℝ) (d:ℝ)) (hx : b.H*T ≤ X) (hX : X ≤ 2*(b.H*T))
    (hc : |c| ≤ 1) :
    frequencies b X c = Icc ⌈(X/4)/((d:ℝ)+c/4)^2⌉ ⌊(X/4)/((a:ℝ)+c/4)^2⌋ := by
  have ht : 0 < T := by linarith
  have hh : 0 < b.H := by linarith [b.Hge]
  have hp : 0 < X := (mul_pos hh ht).trans_le hx
  have had' : (a:ℝ) ≤ d := by exact_mod_cast had
  have ha : (a:ℝ) ∈ b.interval := by rw [hg]; exact ⟨le_rfl, had'⟩
  have ha' : 0 < (a:ℝ) + c/4 := by linarith [(b.inside ha).1, M_ge b hT, (abs_le.mp hc).1]
  have hd' : 0 < (d:ℝ) + c/4 := by linarith
  ext q
  rw [SmallH.mem_frequencies b hT hx hX hc, hg, Set.mem_Icc, mem_Icc, Int.ceil_le, Int.le_floor]
  by_cases hq : 0 < q
  · have hqr : 0 < (q:ℝ) := by exact_mod_cast hq
    have hs : 0 < saddlePoint X c q + c/4 := by
      unfold saddlePoint
      linarith [show 0 < Real.sqrt (X/q) by positivity]
    have he : (X/4)/(saddlePoint X c q + c/4)^2 = q := by
      rw [show saddlePoint X c q + c/4 = (4*saddlePoint X c q + c)/4 by ring,
        div_pow, div_div_eq_mul_div, show X/4 * 4^2 = 4*X by ring, saddle_equation c hp hqr]
    rw [and_iff_right hq, ← he,
      div_le_div_iff_of_pos_left (by positivity) (by positivity) (by positivity),
      div_le_div_iff_of_pos_left (by positivity) (by positivity) (by positivity),
      sq_le_sq₀ hs.le hd'.le, sq_le_sq₀ ha'.le hs.le,
      add_le_add_iff_right, add_le_add_iff_right, and_comm]
  · have hqr : (q:ℝ) ≤ 0 := by exact_mod_cast le_of_not_gt hq
    have hlt : (q:ℝ) < (X/4)/((d:ℝ)+c/4)^2 := hqr.trans_lt (by positivity)
    simp [hq, hlt.not_ge]

end GaussCircle.Dual.Sharp
