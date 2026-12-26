import PencilExtreme
namespace StackPencil
open Finset Module
open scoped Classical RealInnerProductSpace
noncomputable section
variable {F : Type*} [Field F] [Algebra F ℝ]
set_option maxHeartbeats 1800000

/-- After a common dilation the chosen height gap is t. Replacing t
by zero must leave every other (unordered) gap nonzero. -/
def Isolated (F : Type*) [Field F] [Algebra F ℝ] (t : ℝ) (K : Finset ℝ) : Prop :=
  ∃ k ∈ K, ∃ l ∈ K, k ≠ l ∧ ∀ u ∈ K, ∀ v ∈ K, u ≠ v →
    (u ≠ l ∨ v ≠ k) → (v ≠ l ∨ u ≠ k) →
    ∃ c d : F, c ≠ 0 ∧ t*(u-v)=(l-k)*(algebraMap F ℝ c + t*algebraMap F ℝ d)

variable {A K : Finset ℝ} {t : ℝ}

lemma scaled {o x y z : ℝ} {c d : F}
    (hx : x ∈ A) (hy : y ∈ A) (hc : c ≠ 0)
    (he : t*(y-x) = z*(algebraMap F ℝ c + t*algebraMap F ℝ d))
    (hz : z ∈ space F A o) : z ∈ (space F A o).map (LinearMap.mulLeft F t) := by
  let X := space F A o
  have hm : y-x ∈ X := by
    rw [show y-x=y-o-(x-o) by ring]
    exact X.sub_mem (mem_space F hy o) (mem_space F hx o)
  refine Submodule.mem_map.mpr ⟨c⁻¹ • (y-x-d • z),
    X.smul_mem _ (X.sub_mem hm (X.smul_mem _ hz)),?_⟩
  rw [LinearMap.mulLeft_apply,Algebra.smul_def,Algebra.smul_def,map_inv₀]
  have hn := (map_ne_zero_iff (algebraMap F ℝ) (algebraMap F ℝ).injective).mpr hc
  field_simp
  linarith

lemma erase_collision {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (s : Finset X) (f : X → Y) {a b : X} (ha : a ∈ s) (hb : b ∈ s) (hn : a ≠ b)
    (he : f a=f b) (hx : ∀ x ∈ s, ∀ y ∈ s, f x=f y → x=y ∨ x=a ∨ y=a) :
    (s.image f).card+1=s.card := by
  have hi : Set.InjOn f ((s.erase a : Finset X) : Set X) := by
    intro x h y h' eq
    obtain ⟨hnx,hx'⟩ := mem_erase.mp h
    obtain ⟨hny,hy'⟩ := mem_erase.mp h'
    exact (hx x hx' y hy' eq).resolve_right (not_or.mpr ⟨hnx,hny⟩)
  have hs : s.image f = (s.erase a).image f := by
    refine Subset.antisymm ?_ (image_mono _ (erase_subset _ _))
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    by_cases h : x=a
    · subst x;exact mem_image.mpr ⟨b,mem_erase.mpr ⟨hn.symm,hb⟩,he.symm⟩
    exact mem_image_of_mem _ (mem_erase.mpr ⟨h,hx⟩)
  rw [hs,card_image_of_injOn hi,card_erase_add_one ha]

def sums (A K : Finset ℝ) (r : ℝ) :=
  (A.product K).image fun x => x.1 + r*x.2

/-- The slope is chosen in the original reals. We get exactly
one collision, not a statement about a deformed set. -/
theorem one_collision (ha : 1 < A.card) {o : ℝ} (ho : o ∈ A)
    (hk : Isolated F t K) {n : ℕ} (hi : Enough F t n)
    (hn : finrank F (space F A o) < n) :
    ∃ r : ℝ, r ≠ 0 ∧ (sums A K r).card+1=A.card*K.card := by
  obtain ⟨a,ha',b,hb,hout,hun⟩ := rare_difference ha ho hi hn
  obtain ⟨k,hk,l,hl,hne,h⟩ := hk
  have hz : b-a ∈ space F A o := by
    rw [show b-a=b-o-(a-o) by ring]
    exact (space F A o).sub_mem (mem_space F hb o) (mem_space F ha' o)
  have hd : b-a ≠ 0 := fun e => hout (e.symm ▸ zero_mem _)
  let r := (b-a)/(l-k)
  have hgap := sub_ne_zero.mpr (Ne.symm hne)
  have hr : r*(l-k)=b-a := div_mul_cancel₀ _ hgap
  refine ⟨r,div_ne_zero hd hgap,?_⟩
  rw [←card_product]
  unfold sums
  apply erase_collision _ _ (a:=(a,l)) (b:=(b,k)) (mem_product.mpr ⟨ha',hl⟩)
    (mem_product.mpr ⟨hb,hk⟩) (fun e => hne (congrArg Prod.snd e).symm) (by dsimp;linarith)
  rintro ⟨x,u⟩ hx ⟨y,v⟩ hy he
  obtain ⟨hx,hu⟩ := mem_product.mp hx
  obtain ⟨hy,hv⟩ := mem_product.mp hy
  change x+r*u=y+r*v at he
  by_cases huv : u=v
  · subst v;exact Or.inl (Prod.ext (by dsimp;linarith) rfl)
  by_cases hf : u=l ∧ v=k
  · obtain ⟨rfl,rfl⟩ := hf
    have hh := hun x hx y hy (by linarith)
    exact Or.inr (Or.inl (Prod.ext hh.1 rfl))
  by_cases hg : v=l ∧ u=k
  · obtain ⟨rfl,rfl⟩ := hg
    have hh := hun y hy x hx (by linarith)
    exact Or.inr (Or.inr (Prod.ext hh.1 rfl))
  obtain ⟨c,d,hc,ht⟩ := h u hu v hv huv (by tauto) (by tauto)
  exfalso
  apply hout
  apply scaled (t:=t) (d:=d) hx hy hc _ hz
  rw [show y-x=r*(u-v) by linarith,←hr]
  linear_combination r*ht

#print axioms scaled
#print axioms erase_collision
#print axioms one_collision
end
end StackPencil
