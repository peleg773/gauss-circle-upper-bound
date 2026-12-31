module

public import GaussCircle.SampleLogs

/-! Transfer the estimates of [H, (II.9.1)–(II.9.2)] and Lemma 7
to the sampled points. W denotes H/R, and C is the fixed constant
in the frequency and spatial windows. -/
set_option maxHeartbeats 1200000
@[expose] public noncomputable section
namespace GaussCircle.Sampling
open Real

/-- Physical-scale estimates on the actual normalized maximal norms.
The extra upper bounds on W and Y restrict the hypotheses to the range
needed here. No exponents p or m occur in these analytic inputs. -/
def MomentEstimate (o : Order) : Prop :=
  ∀ C c : ℝ, 2 ≤ C → 2 ≤ c → ∀ η : ℝ, 0 < η → ∃ A : ℝ, 0 < A ∧
    ∀ T W Y t K L : ℝ, 4 ≤ T → 2 ≤ W → W ≤ T → 0 < Y → Y ≤ W^10 →
      1 ≤ t → t ≤ c*W → comparable c K (Y*t/W) → comparable c L (W*t) →
        o.valid W Y → Arc.norm o.q K L t C ≤ A*T^η*t*o.factor W Y

theorem norms_of_moment {o : Order} (src : MomentEstimate o) : Norms o := by
  intro C c hC hc η he
  let d := min (η/20) (1/1000000)
  have hd : 0 < d := by unfold d; positivity
  have hd' : d ≤ 1/1000000 := min_le_right ..
  have hd'' : d ≤ η/20 := min_le_left ..
  obtain ⟨A,hA,hest⟩ := src C c hC hc (η/2) (half_pos he)
  obtain ⟨T₀,h₀,hlarge⟩ := logs_eventually c hd
  refine ⟨4*A,T₀,by positivity,h₀,?_⟩
  intro T ht hT p m hr ho u _ _ k N R K L s
  have tp : 0 < T := by linarith
  have hb : 1 < T := by linarith
  have wp : 0 < T^(h p m)/R := div_pos (by positivity) s.r_pos
  have yp : 0 < T^(h p m)*N/R^2 :=
    div_pos (mul_pos (by positivity) s.n_pos) (pow_pos s.r_pos 2)
  let a := logb T (T^(h p m)/R)
  let b := logb T (T^(h p m)*N/R^2)
  have ea : T^a = T^(h p m)/R := rpow_logb tp hb.ne' wp
  have eb : T^b = T^(h p m)*N/R^2 := rpow_logb tp hb.ne' yp
  obtain ⟨cc,cl⟩ := hlarge T hT
  obtain ⟨h₁,h₂,h₃,h₄⟩ := log_scales ht hc hd cc cl s
  have hu : 0 ≤ u := le_max_right ..
  have hu' : p+u ≤ 5/7 := hr.2.2.2.2.2.2.2.le
  have hup : u ≤ edge p := max_le hr.2.2.2.2.2.2.1.le (by unfold edge; linarith [hr.1])
  obtain ⟨ha,ha',hba,hvalid⟩ := valid_range hb hr hup hu hu' hd' h₁ h₂ h₃ h₄
  rw [ho] at hvalid
  have hW : 2 ≤ T^a := hc.trans (cc.trans (Real.rpow_le_rpow_of_exponent_le hb.le ha))
  have hW' : T^a ≤ T := Real.rpow_le_self_of_one_le hb.le ha'
  have hY : T^b ≤ (T^a)^10 := by
    rw [← Real.rpow_mul_natCast tp.le]
    apply Real.rpow_le_rpow_of_exponent_le hb.le
    push_cast
    change b ≤ 10*a at hba
    linarith
  have hK : comparable c K (T^b*T^k/T^a) := by
    have rp := s.r_pos
    rw [ea,eb,show T^(h p m)*N/R^2*T^k/(T^(h p m)/R) = N*T^k/R by field_simp]
    exact s.horizontal
  have hL : comparable c L (T^a*T^k) := by
    rw [ea,div_mul_eq_mul_div]
    exact s.vertical
  have est := hest T (T^a) (T^b) (T^k) K L ht hW hW' (by positivity) hY
    (Real.one_le_rpow hb.le s.k_nonneg) (by rw [ea]; exact s.denom) hK hL hvalid
  apply est.trans
  apply (mul_le_mul_of_nonneg_left (factor_bound hb (hd.trans_le ha) b o)
    (by positivity : 0 ≤ A*T^(η/2)*T^k)).trans
  have hl : o.power a b ≤ o.loss p u + 10*d := power_change o hd h₂ h₃
  calc
    _ = 4*A*T^(η/2+k+o.power a b) := by rw [Real.rpow_add tp,Real.rpow_add tp]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hb.le (by linarith)) (by positivity)

end GaussCircle.Sampling
