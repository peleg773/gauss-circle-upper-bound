module

public import GaussCircle.WhitneyFamily

/-! Ordered Whitney rectangles on page 21. The label is constant
on an entire product of two cells, including points on boundaries. -/
set_option maxHeartbeats 1000000
@[expose] public noncomputable section
namespace GaussCircle.Sieve.Separation.Whitney
open Finset
open scoped ComplexConjugate

variable {J n a d j : ℕ} {k l k' l' : Fin J} {i : Fin (depth J)}

theorem same_parent (h : cell k (n+1) = cell l (n+1)) : cell k n = cell l n := by
  have := child k n
  have := child l n
  omega

theorem same_ancestor (h : cell k n = cell l n) (e : a ≤ n) : cell k a = cell l a := by
  induction e with
  | refl => exact h
  | step _ ih => exact ih (same_parent h)

theorem same_tag (h : tag k l = some i)
    (u : cell k' i.val = cell k i.val) (v : cell l' i.val = cell l i.val) :
    tag k' l' = some i := by
  rw [tag_iff] at h ⊢
  simpa only [apart,u,v,same_ancestor u (Nat.sub_le i.val 1),
    same_ancestor v (Nat.sub_le i.val 1)] using h

def fibre (θ : Finset (Fin J)) (n : ℕ) (u : ℤ) := θ.filter fun k => cell k n = u

def factor (b : Fin J → ℂ) (S : Finset (Fin J)) (y : Point) :=
  ∑ k ∈ S, b k * wave (k.val+1) y

theorem fibre_fits (θ : Finset (Fin J)) (n : ℕ) (u : ℤ) :
    Fits (fibre θ n u) (mesh n) := by
  refine ⟨u*mesh n,?_⟩
  intro k hk
  obtain ⟨p,q⟩ := location k n
  rw [(mem_filter.mp hk).2] at p q
  constructor <;> linarith only [p,q]

def tagged (i : Fin (depth J)) (θ : Finset (Fin J)) :=
  (θ ×ˢ θ).filter fun p => tag p.1 p.2 = some i

def key (n : ℕ) (p : Fin J × Fin J) := (cell p.1 n,cell p.2 n)

def keys (i : Fin (depth J)) (θ : Finset (Fin J)) :=
  (tagged i θ).image (key i.val)

abbrev Rect (J : ℕ) := (_ : Finset (Fin J)) × ℤ × ℤ

def rects (S : Caps J) (i : Fin (depth J)) : Finset (Rect J) := S.sigma (keys i)

def Rect.left (R : Rect J) (n : ℕ) := fibre R.1 n R.2.1

def Rect.right (R : Rect J) (n : ℕ) := fibre R.1 n R.2.2

def Rect.weight (R : Rect J) (b : Fin J → ℂ) (n : ℕ) (y : Point) :=
  factor b (R.left n) y * conj (factor b (R.right n) y)

theorem mem_keys {θ : Finset (Fin J)} {x : ℤ × ℤ} :
    x ∈ keys i θ ↔ ∃ k ∈ θ, ∃ l ∈ θ, tag k l = some i ∧
      cell k i.val = x.1 ∧ cell l i.val = x.2 := by
  constructor
  · intro hx
    obtain ⟨⟨k,l⟩,h,rfl⟩ := mem_image.mp hx
    obtain ⟨m,t⟩ := mem_filter.mp h
    exact ⟨k,(mem_product.mp m).1,l,(mem_product.mp m).2,t,rfl,rfl⟩
  · rintro ⟨k,hk,l,hl,h,e,f⟩
    exact mem_image.mpr ⟨(k,l),mem_filter.mpr ⟨mem_product.mpr ⟨hk,hl⟩,h⟩,Prod.ext e f⟩

theorem rect_tag {R : Rect J} {S : Caps J} (h : R ∈ rects S i)
    (u : k ∈ R.left i.val) (v : l ∈ R.right i.val) : tag k l = some i := by
  obtain ⟨k',_,l',_,ht,e,f⟩ := mem_keys.mp (mem_sigma.mp h).2
  exact same_tag ht ((mem_filter.mp u).2.trans e.symm) ((mem_filter.mp v).2.trans f.symm)

theorem rectangle {θ : Finset (Fin J)} {x : ℤ × ℤ} (h : x ∈ keys i θ) :
    (tagged i θ).filter (fun p => key i.val p = x) =
      fibre θ i.val x.1 ×ˢ fibre θ i.val x.2 := by
  obtain ⟨k',_,l',_,ht,e,f⟩ := mem_keys.mp h
  ext ⟨k,l⟩
  simp only [tagged,key,fibre,mem_filter,mem_product,Prod.ext_iff]
  exact ⟨fun ⟨⟨⟨u,v⟩,_⟩,p,q⟩ => ⟨⟨u,p⟩,v,q⟩,
    fun ⟨⟨u,p⟩,v,q⟩ => ⟨⟨⟨u,v⟩,same_tag ht (p.trans e.symm) (q.trans f.symm)⟩,p,q⟩⟩

/-- The sum used for the level estimate is exactly a sum of products
indexed by the occupied ordered rectangles. -/
theorem expand (b : Fin J → ℂ) (S : Caps J) (i : Fin (depth J)) (y : Point) :
    pairSum b S tag (some i) y = ∑ R ∈ rects S i, R.weight b i.val y := by
  let F (p : Fin J × Fin J) :=
    (b p.1 * wave (p.1.val+1) y) * conj (b p.2 * wave (p.2.val+1) y)
  unfold pairSum grouped rects
  rw [sum_sigma]
  refine sum_congr rfl fun θ _ => ?_
  calc
    _ = ∑ p ∈ tagged i θ, F p := by rw [tagged,sum_filter,sum_product]
    _ = ∑ x ∈ keys i θ, ∑ p ∈ tagged i θ with key i.val p = x, F p :=
      (sum_fiberwise_of_maps_to (fun _ h => mem_image_of_mem _ h) F).symm
    _ = _ := by
      refine sum_congr rfl fun x hx => ?_
      rw [rectangle hx,sum_product]
      simp only [Rect.weight,Rect.left,Rect.right,factor,map_sum,sum_mul,mul_sum,F]
      rw [sum_comm]

end GaussCircle.Sieve.Separation.Whitney
