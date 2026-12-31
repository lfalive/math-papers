import RbMoment

open Finset
namespace RankSpacing

def near (l d : ℕ) : Edges :=
  ((range l) ×ˢ (range l)).filter (fun e => e.1<e.2 ∧ e.2≤e.1+d)

theorem near_ne {l d : ℕ} : ∀ e∈near l d, e.1≠e.2 :=
  fun _ he => ne_of_lt (mem_filter.mp he).2.1

theorem near_size (l d : ℕ) : (near l d).card ≤ l*d := by
  let f := fun t : ℕ × ℕ => (t.1,t.1+1+t.2)
  have h : near l d ⊆ (range l ×ˢ range d).image f := by
    rintro ⟨x,y⟩ he
    obtain ⟨hm,h1,h2⟩ := mem_filter.mp he
    change x<y at h1
    change y≤x+d at h2
    refine mem_image.mpr ⟨(x,y-(x+1)),mem_product.mpr
      ⟨(mem_product.mp hm).1,mem_range.mpr (show y-(x+1)<d by omega)⟩,?_⟩
    exact Prod.ext rfl (show x+1+(y-(x+1))=y by omega)
  exact (card_le_card h).trans (card_image_le.trans (by rw [card_product,card_range,card_range]))

theorem near_verts (l d : ℕ) : verts (near l d) ⊆ range l := by
  intro x hx
  rcases mem_union.mp hx with h|h
  · obtain ⟨e,he,rfl⟩ := mem_image.mp h
    exact (mem_product.mp (mem_filter.mp he).1).1
  · obtain ⟨e,he,rfl⟩ := mem_image.mp h
    exact (mem_product.mp (mem_filter.mp he).1).2

def separated (d : ℕ) (S : Finset ℕ) :=
  ∀ x∈S, ∀ y∈S, x<y → x+d<y

variable {l d s : ℕ} {A Z : Finset ℕ}

theorem near_free (ha : A ⊆ range l)
    (hc : ∀ x∈A, ∀ y∈A, (x,y) ∈ near l d → x∈Z ∨ y∈Z) :
    separated d (A \ Z) := by
  intro x hx y hy h
  obtain ⟨hx,hx'⟩ := mem_sdiff.mp hx
  obtain ⟨hy,hy'⟩ := mem_sdiff.mp hy
  by_contra! hn
  exact (hc x hx y hy (mem_filter.mpr
    ⟨mem_product.mpr ⟨ha hx,ha hy⟩,h,hn⟩)).elim hx' hy'

theorem near_runs (hd : 1 ≤ d) (ha : A ⊆ range l)
    (hc : ∀ x∈A, ∀ y∈A, (x,y) ∈ near l d → x∈Z ∨ y∈Z) (a b : ℕ) :
    (A ∩ Ico a b).card ≤ (starts (A ∩ Ico a b)).card+2*(Z ∩ Ico a b).card := by
  apply cut_endpoints
  intro x hx y hy he
  obtain ⟨hx,hx'⟩ := mem_inter.mp hx
  obtain ⟨hy,hy'⟩ := mem_inter.mp hy
  have h : (x,y)∈near l d := mem_filter.mpr
    ⟨mem_product.mpr ⟨ha hx,ha hy⟩,show x<y by omega,show y≤x+d by omega⟩
  exact (hc x hx y hy h).imp (fun h => mem_inter.mpr ⟨h,hx'⟩)
    (fun h => mem_inter.mpr ⟨h,hy'⟩)

theorem line_exception {N : Finset ℕ} {A : ℕ → Finset ℕ} {r W : ℕ}
    (ha : ∀ n∈N, A n ⊆ range l)
    (hw : ∀ U ⊆ range l, U.card = 2*r → (active N A U).card ≤ W) (hd : 1≤d) (s : ℕ) :
    ∃ D ⊆ N, D.card*s.choose r ≤ (l*d).choose r*W ∧
      ∀ n ∈ N, n∉D → ∃ Z ⊆ A n, Z.card < 2*s ∧ separated d (A n \ Z) ∧
        (A n).card ≤ (starts (A n)).card+2*Z.card ∧
        ∀ a b, (A n ∩ Ico a b).card ≤
          (starts (A n ∩ Ico a b)).card + 2*(Z ∩ Ico a b).card := by
  obtain ⟨D,hD,he,h⟩ := graph_clean (A:=A) (N:=N) (r:=r) (W:=W) (E:=near l d)
    near_ne (fun U hu => hw U (Subset.trans hu (near_verts _ _))) s
  refine ⟨D,hD,he.trans (Nat.mul_le_mul_right W (Nat.choose_le_choose _ (near_size l d))),?_⟩
  intro n hn hh
  obtain ⟨Z,hz,hs,hc⟩ := h n hn hh
  have h' := ha n hn
  refine ⟨Z,hz,hs,near_free h' hc,?_,near_runs hd h' hc⟩
  apply cut_endpoints
  intro x hx y hy eq
  exact hc x hx y hy (mem_filter.mpr
    ⟨mem_product.mpr ⟨h' hx,h' hy⟩,show x<y by omega,show y≤x+d by omega⟩)

end RankSpacing

#print axioms RankSpacing.near_ne
#print axioms RankSpacing.near_size
#print axioms RankSpacing.near_verts
#print axioms RankSpacing.near_free
#print axioms RankSpacing.near_runs
#print axioms RankSpacing.line_exception
