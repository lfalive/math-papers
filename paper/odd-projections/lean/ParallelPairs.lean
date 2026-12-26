import LargeGap
namespace StackPencil
open Finset Module
open scoped Classical RealInnerProductSpace
noncomputable section
variable {F : Type*} [Field F] [Algebra F ℝ]
set_option maxHeartbeats 1800000

variable {A K : Finset ℝ} {a b δ : ℝ}

def starts (K : Finset ℝ) (δ : ℝ) := K.filter fun u => u-δ ∈ K

theorem parallel_count (ha : a ∈ A) (hb : b ∈ A) (hne : b-a ≠ 0)
    (huniq : ∀ x ∈ A, ∀ y ∈ A, y-x=b-a → x=a ∧ y=b)
    (r : ℝ) (hr : r*δ=b-a)
    (hex : ∀ x ∈ A, ∀ y ∈ A, ∀ u ∈ K, ∀ v ∈ K, u ≠ v →
      y-x=r*(u-v) → u-v=δ ∨ v-u=δ) :
    (sums A K r).card+(starts K δ).card=A.card*K.card := by
  let D := ({a} : Finset ℝ).product (starts K δ)
  let S := A.product K
  let f := fun p : Point => p.1+r*p.2
  have hs : D ⊆ S := by
    rintro ⟨x,u⟩ hp
    obtain ⟨hx,hu⟩ := mem_product.mp hp
    exact mem_product.mpr ⟨(mem_singleton.mp hx).symm ▸ ha,(mem_filter.mp hu).1⟩
  have hdel (x) (hx : x ∈ A) (y) (hy : y ∈ A) (u) (hu : u ∈ K) (v) (hv : v ∈ K)
      (e : v-u=δ) (eq : y+r*v=x+r*u) : (y,v) ∈ D := by
    have hy' := (huniq y hy x hx (by rw [←hr,←e];linarith)).1
    exact mem_product.mpr ⟨mem_singleton.mpr hy',
      mem_filter.mpr ⟨hv,by rwa [show v-δ=u by linarith]⟩⟩
  have hinj : Set.InjOn f ((S \ D : Finset Point) : Set Point) := by
    rintro ⟨x,u⟩ hp ⟨y,v⟩ hq eq
    obtain ⟨hp,hp'⟩ := mem_sdiff.mp hp
    obtain ⟨hq,hq'⟩ := mem_sdiff.mp hq
    obtain ⟨hx,hu⟩ := mem_product.mp hp
    obtain ⟨hy,hv⟩ := mem_product.mp hq
    change x+r*u=y+r*v at eq
    by_cases huv : u=v
    · exact Prod.ext (by dsimp;rw [huv] at eq;linarith) huv
    rcases hex x hx y hy u hu v hv huv (by linarith) with h|h
    · exact (hp' (hdel y hy x hx v hv u hu h eq)).elim
    exact (hq' (hdel x hx y hy u hu v hv h eq.symm)).elim
  have him : S.image f = (S \ D).image f := by
    refine Subset.antisymm ?_ (image_mono _ sdiff_subset)
    intro z hz
    obtain ⟨⟨x,u⟩,hp,rfl⟩ := mem_image.mp hz
    by_cases h : (x,u) ∈ D
    · obtain ⟨hx,hu⟩ := mem_product.mp h
      have he : x=a := mem_singleton.mp hx
      have hn : (b,u-δ) ∉ D := fun h => hne (sub_eq_zero.mpr (mem_singleton.mp (mem_product.mp h).1))
      refine mem_image.mpr ⟨(b,u-δ),
        mem_sdiff.mpr ⟨mem_product.mpr ⟨hb,(mem_filter.mp hu).2⟩,hn⟩,?_⟩
      dsimp [f];linarith
    exact mem_image_of_mem f (mem_sdiff.mpr ⟨hp,h⟩)
  have hc : D.card=(starts K δ).card := by simp [D]
  change (S.image f).card + _ = _
  rw [him,card_image_of_injOn hinj,←hc,card_sdiff_add_card_eq_card hs]
  exact card_product _ _

#print axioms parallel_count
end
end StackPencil
