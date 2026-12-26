import PencilCollision
namespace StackPencil
open Finset Module
open scoped Classical RealInnerProductSpace
noncomputable section
variable {F : Type*} [Field F] [Algebra F ℝ]
set_option maxHeartbeats 1800000

variable {t k l : ℝ} {K A B : Finset ℝ}

/-- The two distinguished levels need not have the same horizontal support. -/
theorem row_extreme (f : ℝ →+ ℝ) {p q : ℝ} (hp : p ∈ A) (hq : q ∈ B)
    (hne : f p < f q) :
    ∃ a ∈ A, ∃ b ∈ B, f a < f b ∧
      ∀ x ∈ A, ∀ y ∈ B, y-x = b-a → x=a ∧ y=b := by
  obtain ⟨u,hu,hlo⟩ := exists_min_image A f ⟨_,hp⟩
  obtain ⟨v,hv,hhi⟩ := exists_max_image B f ⟨_,hq⟩
  let L := A.filter (fun x => f x=f u)
  let R := B.filter (fun x => f x=f v)
  have hl : L.Nonempty := ⟨u,mem_filter.mpr ⟨hu,rfl⟩⟩
  have hr : R.Nonempty := ⟨v,mem_filter.mpr ⟨hv,rfl⟩⟩
  let a := L.min' hl
  let b := R.max' hr
  obtain ⟨ha,he⟩ : a ∈ A ∧ f a=f u := mem_filter.mp (min'_mem L hl)
  obtain ⟨hb,hg⟩ : b ∈ B ∧ f b=f v := mem_filter.mp (max'_mem R hr)
  refine ⟨a,ha,b,hb,by linarith [hlo p hp,hhi q hq],?_⟩
  intro x hx y hy heq
  have h1 := hlo x hx
  have h2 := hhi y hy
  have ht := congrArg f heq
  rw [map_sub,map_sub] at ht
  have hx' : a ≤ x := min'_le L x (mem_filter.mpr ⟨hx,by linarith⟩)
  have hy' : y ≤ b := le_max' R y (mem_filter.mpr ⟨hy,by linarith⟩)
  constructor <;> linarith

lemma rare_between {p q : ℝ} (hp : p ∈ A) (hq : q ∈ B)
    {Y : Submodule F ℝ} (hne : q-p ∉ Y) :
    ∃ a ∈ A, ∃ b ∈ B, b-a ∉ Y ∧
      ∀ x ∈ A, ∀ y ∈ B, y-x = b-a → x=a ∧ y=b := by
  obtain ⟨φ,hφ,hker⟩ := Submodule.exists_le_ker_of_notMem hne
  let f := (algebraMap F ℝ).toAddMonoidHom.comp φ.toAddMonoidHom
  have hz (d) (h : d ∈ Y) : f d=0 := by
    change algebraMap F ℝ (φ d) = 0
    rw [show φ d = 0 from hker h,map_zero]
  have hn : f p ≠ f q := by
    intro he
    have he' : φ p=φ q := (algebraMap F ℝ).injective he
    exact hφ (by rw [map_sub,he',sub_self])
  rcases lt_or_gt_of_ne hn with h|h
  · obtain ⟨a,ha,b,hb,hl,hu⟩ := row_extreme f hp hq h
    refine ⟨a,ha,b,hb,?_,hu⟩
    intro hm
    have := hz _ hm
    rw [map_sub] at this
    linarith
  obtain ⟨a,ha,b,hb,hl,hu⟩ := row_extreme (-f) hp hq (by simpa using h)
  refine ⟨a,ha,b,hb,?_,hu⟩
  intro hm
  have := hz _ hm
  rw [map_sub] at this
  simp only [AddMonoidHom.neg_apply] at hl
  linarith

abbrev Point := ℝ × ℝ
def row (S : Finset Point) (k : ℝ) := (S.image Prod.fst).filter fun x => (x,k) ∈ S
lemma row_iff {S : Finset Point} {x k : ℝ} : x ∈ row S k ↔ (x,k) ∈ S :=
  ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨mem_image.mpr ⟨(x,k),h,rfl⟩,h⟩⟩

def Gap (F : Type*) [Field F] [Algebra F ℝ] (t : ℝ) (K : Finset ℝ) (k l : ℝ) :=
  k ≠ l ∧ ∀ u ∈ K, ∀ v ∈ K, u ≠ v →
    (u ≠ l ∨ v ≠ k) → (v ≠ l ∨ u ≠ k) →
    ∃ c d : F, c ≠ 0 ∧ t*(u-v)=(l-k)*(algebraMap F ℝ c + t*algebraMap F ℝ d)

theorem row_collision {S : Finset Point} (h : Gap F t (S.image Prod.snd) k l)
    {p q : ℝ} (hp : p ∈ row S l) (hq : q ∈ row S k) {o : ℝ}
    (hne : q-p ∉ (space F (S.image Prod.fst) o).map (LinearMap.mulLeft F t)) :
    ∃ r : ℝ, r ≠ 0 ∧ (S.image fun z => z.1+r*z.2).card+1=S.card := by
  obtain ⟨a,ha,b,hb,hout,hun⟩ := rare_between hp hq hne
  have hz : b-a ∈ space F (S.image Prod.fst) o := by
    rw [show b-a=b-o-(a-o) by ring]
    exact (space F _ o).sub_mem (mem_space F (mem_filter.mp hb).1 o) (mem_space F (mem_filter.mp ha).1 o)
  have hd : b-a ≠ 0 := fun e => hout (e.symm ▸ zero_mem _)
  let r := (b-a)/(l-k)
  have hgap := sub_ne_zero.mpr (Ne.symm h.1)
  have hr : r*(l-k)=b-a := div_mul_cancel₀ _ hgap
  refine ⟨r,div_ne_zero hd hgap,?_⟩
  apply erase_collision _ _ (row_iff.mp ha) (row_iff.mp hb)
    (fun e => h.1 (congrArg Prod.snd e).symm) (by dsimp;linarith)
  rintro ⟨x,u⟩ hx ⟨y,v⟩ hy he
  change x+r*u=y+r*v at he
  by_cases huv : u=v
  · subst v;exact Or.inl (Prod.ext (by dsimp;linarith) rfl)
  by_cases hf : u=l ∧ v=k
  · obtain ⟨rfl,rfl⟩ := hf
    have hh := hun x (row_iff.mpr hx) y (row_iff.mpr hy) (by linarith)
    exact Or.inr (Or.inl (Prod.ext hh.1 rfl))
  by_cases hg : v=l ∧ u=k
  · obtain ⟨rfl,rfl⟩ := hg
    have hh := hun y (row_iff.mpr hy) x (row_iff.mpr hx) (by linarith)
    exact Or.inr (Or.inr (Prod.ext hh.1 rfl))
  obtain ⟨c,d,hc,ht⟩ := h.2 u (mem_image_of_mem Prod.snd hx) v (mem_image_of_mem Prod.snd hy)
    huv (by tauto) (by tauto)
  exfalso
  apply hout
  apply scaled (t:=t) (d:=d) (x:=x) (y:=y) (mem_image_of_mem Prod.fst hx)
    (mem_image_of_mem Prod.fst hy) hc _ hz
  rw [show y-x=r*(u-v) by linarith,←hr]
  linear_combination r*ht

#print axioms rare_between
#print axioms row_collision
end
end StackPencil
