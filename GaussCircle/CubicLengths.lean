module

public import GaussCircle.CubicSpacing
public import GaussCircle.Bounds

/-! The lengths of Lemma 8, including the floor in J, and the
normalized estimate for B on p. 29. -/

@[expose] public noncomputable section
namespace GaussCircle.Cubic

open Real Finset
open scoped Classical

/-- Ordered pairs in the full rectangle passing (45). X is the tolerance
for -A₂, Y for 2A₃ (a signed integer lift in the first test). -/
def pairCount (T H U X Y : ℝ) : ℝ :=
  let I : Finset ℤ := Ico ⌈H⌉ ⌈2*H⌉
  let Q : Finset ℤ := integers (U/100) (2*U)
  ∑ a ∈ I, ∑ b ∈ I, (((Q ×ˢ Q).filter fun p =>
    Tests (coeff T a) (coeff T b) p.1 p.2 X Y).card:ℝ)

def J (T p m : ℝ) : ℝ := ⌊T ^ (x p m)⌋₊

private theorem floor_bounds {L : ℝ} (hl : 1 ≤ L) :
    1 ≤ (⌊L⌋₊:ℝ) ∧ L ≤ 2*(⌊L⌋₊:ℝ) := by
  have h : 1 ≤ (⌊L⌋₊:ℝ) := by exact_mod_cast Nat.floor_pos.mpr hl
  exact ⟨h, by linarith [Nat.lt_floor_add_one L]⟩

private theorem tolerances {U Z L C X Y : ℝ}
    (hU : 0 < U) (hZ : 0 < Z) (hL : 1 ≤ L) (hC : 1 ≤ C)
    (hs : L^4*Z = U^2) (hX : X ≤ C/(⌊L⌋₊:ℝ)^2) (hY : Y ≤ 2*C/(⌊L⌋₊:ℝ)^3) :
    X ≤ Z/32*(1024*C*L/U)^2 ∧ Y ≤ Z/(64*U)*(1024*C*L/U) := by
  obtain ⟨hf, hf'⟩ := floor_bounds hL
  have hp : 0 < L := by linarith
  have hc : 0 < C := by linarith
  have hf₀ : 0 < (⌊L⌋₊:ℝ) := by linarith
  constructor
  · apply hX.trans
    calc
      _ ≤ C/(L/2)^2 := by
        apply div_le_div_of_nonneg_left hc.le (by positivity)
        exact pow_le_pow_left₀ (by positivity) (by linarith) _
      _ ≤ 32768*C^2/L^2 := by
        field_simp
        linarith
      _ = _ := by
        rw [div_pow, ← hs]
        field_simp
        ring
  · apply hY.trans
    calc
      _ ≤ 2*C/(L/2)^3 := by
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        exact pow_le_pow_left₀ (by positivity) (by linarith) _
      _ = Z/(64*U)*(1024*C*L/U) := by
        field_simp
        linarith

private theorem lengths_bound {T H U Z L E C X Y : ℝ}
    (hT : 0 < T) (hH : 1 ≤ H) (hU : 0 < U) (hZ : 0 < Z) (hL : 1 ≤ L)
    (hC : 1 ≤ C) (hX₀ : 0 ≤ X) (hX : X ≤ C/(⌊L⌋₊:ℝ)^2)
    (hY : Y ≤ 2*C/(⌊L⌋₊:ℝ)^3)
    (h₁ : √(T*H) = Z*(√U)^3) (h₂ : L^4*Z = U^2)
    (h₃ : 10^10*C^2*H*L ≤ U) (h₄ : 62*H ≤ Z)
    (h₅ : 10^10*C^2*L^2 ≤ E*U) (h₆ : 10^10*C^2*L^2 ≤ U) (h₇ : 1 ≤ U*E)
    (h₈ : 1 ≤ Z*E^2) (h₉ : U ≤ E^7*Z^3) :
    pairCount T H U X Y ≤
      10^8*H*U*(1+1024*C*L*Z/U) + 10^55*H^2*(1024*C*L)*Z*E*(1+log H) := by
  obtain ⟨hx,hy⟩ := tolerances hU hZ hL hC h₂ hX hY
  have hp : 0 < H := by linarith
  have hl : 0 < L := by linarith
  have hw : 1 ≤ 1024*C*L := by nlinarith
  have hsmall : 372*H*(1024*C*L) ≤ U := by
    have hh : 372*1024*C ≤ 10^10*C^2 := by nlinarith
    linarith [mul_le_mul_of_nonneg_right hh (mul_pos hp hl).le]
  let s : Box := ⟨T,H,U,Z,1024*C*L,X,Y,hT,hH,hU,hZ,hw,hX₀,h₁,hsmall,hx,hy⟩
  have hs : 180*((1024*C*L)^2/U) ≤ E := by
    rw [← mul_div_assoc, div_le_iff₀ hU]
    linarith [sq_nonneg (C*L)]
  have hsmall' : (1024*C*L)^2/U ≤ 1 := by
    rw [div_le_iff₀ hU]
    linarith [sq_nonneg (C*L)]
  exact Box.spacing (s := s) (E := E) ⟨h₄,hs,hsmall',h₇,h₈,h₉⟩

private theorem absorb {T H U Z L E C S : ℝ}
    (hh : 1 ≤ H) (hu : 0 < U) (hc : 1 ≤ C) (ht : H ≤ T)
    (hd : H*U ≤ S) (hd' : H*L*Z ≤ S) (he : H^2*L*Z*E = S) :
    10^8*H*U*(1+1024*C*L*Z/U) + 10^55*H^2*(1024*C*L)*Z*E*(1+log H) ≤
      10^60*C*(1+log T)*S := by
  have hp : 0 < H := by linarith
  have hC : 0 < C := by linarith
  have hs := (mul_pos hp hu).trans_le hd
  have hl := log_le_log hp ht
  have hx : 0 ≤ C*S := by positivity
  have ha : 10^8*H*U*(1+1024*C*L*Z/U) = 10^8*(H*U + 1024*C*(H*L*Z)) := by
    field_simp
  have hb : 10^55*H^2*(1024*C*L)*Z*E*(1+log H) = 10^55*1024*C*S*(1+log H) := by
    rw [← he]; ring
  rw [ha,hb]
  linarith [mul_le_mul_of_nonneg_left hd' hC.le, mul_le_mul_of_nonneg_right hc hs.le,
    mul_le_mul_of_nonneg_right hl hx, mul_nonneg hx (log_nonneg hh)]


/-- Page 29, normalized pair count for the original lengths of Lemma 8.
The extended lower bound 1/2 − 9p/56 on m ensures H U ≤ S, the
cost of the diagonal. For any fixed C the lower threshold on T is uniform
in p and m. X and Y may be smaller than the displayed tolerances. -/
theorem pair_spacing {T p m C X Y : ℝ} (hT : 1 ≤ T)
    (lo : 9/14 ≤ p) (hi : p ≤ 29/42) (ml : 1/2 - 9*p/56 ≤ m) (mh : m ≤ m₀ p)
    (hC : 1 ≤ C) (large : 10^10*C^2 ≤ T^(1/1000:ℝ))
    (hx : 0 ≤ X) (hX : X ≤ C/(J T p m)^2) (hY : Y ≤ 2*C/(J T p m)^3) :
    let H := T ^ (h p m)
    let U := T ^ (p-m)
    pairCount T H U X Y / (H*U)^2 ≤
      10^60*C*(1+log T) * T ^ (-(47*p/28 - 2*m)) := by
  unfold m₀ θ at mh
  let H := T ^ (h p m)
  let U := T ^ (p-m)
  let Z := T ^ (2*m-p)
  let L := T ^ (x p m)
  let E := T ^ (4*p/7-m)
  let S := T ^ (-(47*p/28 - 2*m)) * (H*U)^2
  have ht : 0 < T := by linarith
  have hh : 1 ≤ H := Real.one_le_rpow hT (by unfold h; linarith)
  have hu : 0 < U := by unfold U; positivity
  have hz : 0 < Z := by unfold Z; positivity
  have hl : 1 ≤ L := Real.one_le_rpow hT (by unfold x; linarith)
  have hp : 0 < H := by linarith
  have h₁ : √(T*H) = Z*(√U)^3 := by
    unfold H U Z
    rw [← Real.rpow_one T, Real.rpow_one, show T*T^(h p m) = T^(1+h p m) by
      rw [Real.rpow_add ht, Real.rpow_one], sqrt_eq_rpow, sqrt_eq_rpow,
      ← Real.rpow_mul ht.le, ← Real.rpow_mul_natCast (by positivity : 0 ≤ T^(p-m)),
      ← Real.rpow_mul ht.le, ← Real.rpow_add ht]
    congr 1
    unfold h
    push_cast
    ring
  have h₂ : L^4*Z = U^2 := by
    unfold L Z U
    rw [← Real.rpow_mul_natCast ht.le, ← Real.rpow_mul_natCast ht.le, ← Real.rpow_add ht]
    congr 1
    unfold x
    push_cast
    ring
  have h₃ : 10^10*C^2*H*L ≤ U := by
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right large hp.le)
      (show 0 ≤ L by linarith)).trans
    unfold H L U
    rw [← Real.rpow_add ht, ← Real.rpow_add ht]
    exact Real.rpow_le_rpow_of_exponent_le hT (by unfold h x; linarith)
  have h₄ : 62*H ≤ Z := by
    have hq : 62 ≤ T^(1/1000:ℝ) := by nlinarith
    apply (mul_le_mul_of_nonneg_right hq hp.le).trans
    unfold H Z
    rw [← Real.rpow_add ht]
    exact Real.rpow_le_rpow_of_exponent_le hT (by unfold h; linarith)
  have h₅ : 10^10*C^2*L^2 ≤ E*U := by
    apply (mul_le_mul_of_nonneg_right large (sq_nonneg L)).trans
    unfold L E U
    rw [← Real.rpow_mul_natCast ht.le, ← Real.rpow_add ht, ← Real.rpow_add ht]
    apply Real.rpow_le_rpow_of_exponent_le hT
    unfold x
    push_cast
    linarith
  have h₆ : 10^10*C^2*L^2 ≤ U := by
    apply (mul_le_mul_of_nonneg_right large (sq_nonneg L)).trans
    unfold L U
    rw [← Real.rpow_mul_natCast ht.le, ← Real.rpow_add ht]
    apply Real.rpow_le_rpow_of_exponent_le hT
    unfold x
    push_cast
    linarith
  have h₇ : 1 ≤ U*E := by
    unfold U E
    rw [← Real.rpow_add ht]
    exact Real.one_le_rpow hT (by linarith)
  have h₈ : 1 ≤ Z*E^2 := by
    unfold Z E
    rw [← Real.rpow_mul_natCast ht.le, ← Real.rpow_add ht]
    apply Real.one_le_rpow hT
    push_cast
    linarith
  have h₉ : U ≤ E^7*Z^3 := by
    unfold U E Z
    rw [← Real.rpow_mul_natCast ht.le, ← Real.rpow_mul_natCast ht.le, ← Real.rpow_add ht]
    apply Real.rpow_le_rpow_of_exponent_le hT
    push_cast
    linarith
  have hs : S = T ^ (-(47*p/28 - 2*m) + (h p m + (p-m))*2) := by
    unfold S H U
    rw [← Real.rpow_add ht, ← Real.rpow_mul_natCast ht.le, ← Real.rpow_add ht]
    push_cast
    rfl
  have hd : H*U ≤ S := by
    rw [hs]
    unfold H U
    rw [← Real.rpow_add ht]
    exact Real.rpow_le_rpow_of_exponent_le hT (by unfold h; linarith)
  have hd' : H*L*Z ≤ S := by
    rw [hs]
    unfold H L Z
    rw [← Real.rpow_add ht, ← Real.rpow_add ht]
    exact Real.rpow_le_rpow_of_exponent_le hT (by unfold h x; linarith)
  have he : H^2*L*Z*E = S := by
    rw [hs]
    unfold H L Z E
    rw [← Real.rpow_mul_natCast ht.le, ← Real.rpow_add ht, ← Real.rpow_add ht,
      ← Real.rpow_add ht]
    congr 1
    unfold h x
    push_cast
    ring
  have hh' : H ≤ T := (Real.rpow_le_rpow_of_exponent_le hT
    (by unfold h; linarith : h p m ≤ 1)).trans_eq (Real.rpow_one T)
  have hb := (lengths_bound ht hh hu hz hl hC hx hX hY h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉).trans
    (absorb hh hu hC hh' hd hd' he)
  apply (div_le_iff₀ (show 0 < (H*U)^2 by positivity)).mpr
  rw [mul_assoc (10^60*C*(1+log T))]
  exact hb

end GaussCircle.Cubic
