import Boxes
namespace FixedTotals
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V]
set_option maxHeartbeats 1700000

def rights (A : Mat V) (v : V ⊕ V) : Finset (V × V) :=
  univ.filter (fun p => A p.1 p.2 ∧ Sum.elim (fun i => p.1 = i) (fun j => p.2 = j) v)
def demand (A : Mat V) (c : V → ℕ) := Sum.elim c (fun j => col A j - c j)

lemma rights_card (A : Mat V) (s : Finset (V ⊕ V)) :
    (s.biUnion (rights A)).card = (∑ j ∈ s.toRight, col A j) + area A s.toLeft s.toRightᶜ := by
  let X := ((univ ×ˢ s.toRight) : Finset (V × V)).filter (fun p => A p.1 p.2)
  let Y := (s.toLeft ×ˢ s.toRightᶜ).filter (fun p => A p.1 p.2)
  have hd : Disjoint X Y := by
    apply disjoint_left.mpr
    rintro ⟨x,y⟩ hx hy
    simp [X,Y] at hx hy
    exact hy.1.2 hx.1
  have he : s.biUnion (rights A) = X ∪ Y := by
    ext ⟨i,j⟩
    simp only [mem_biUnion,rights,mem_filter,mem_univ,true_and,mem_union,X,Y,
      mem_product,mem_compl,mem_toLeft,mem_toRight]
    constructor
    · rintro ⟨v,hv,ha,h⟩
      cases v with
      | inl x =>
        change i = x at h
        subst x
        by_cases hj : Sum.inr j ∈ s
        · exact .inl ⟨hj,ha⟩
        · exact .inr ⟨⟨hv,hj⟩,ha⟩
      | inr y =>
        change j = y at h
        subst y
        exact .inl ⟨hv,ha⟩
    · rintro (⟨hj,ha⟩|⟨⟨hi,_⟩,ha⟩)
      · exact ⟨.inr j,hj,ha,rfl⟩
      · exact ⟨.inl i,hi,ha,rfl⟩
  have hx : X.card = ∑ j ∈ s.toRight, col A j := by
    unfold X
    rw [←area_card,area,sum_comm]
    simp only [col_eq]
  rw [he,card_union_of_disjoint hd,hx,area_card]

lemma request (A : Mat V) (c : V → ℕ) (hc : ∀ i, c i ≤ col A i) (h : Cuts A c) :
    ∀ s : Finset (V ⊕ V), ∑ i ∈ s, demand A c i ≤ (s.biUnion (rights A)).card := by
  intro s
  rw [rights_card,sum_sum_eq_sum_toLeft_add_sum_toRight]
  simp only [demand,Sum.elim_inl,Sum.elim_inr]
  have he : ∑ j ∈ s.toRight, (col A j - c j) + ∑ j ∈ s.toRight, c j =
      ∑ j ∈ s.toRight, col A j := by
    rw [←sum_add_distrib]
    exact sum_congr rfl fun j _ => Nat.sub_add_cancel (hc j)
  have hb := h s.toLeft s.toRight
  omega

lemma directed (A : Mat V) (c : V → ℕ) (hc : ∀ i, c i ≤ col A i) (h : Cuts A c) :
    ∃ D, Fits A D c := by
  obtain ⟨g,hg,hn,hd⟩ := multiHall _ _ (request A c hc h)
  let D := fun i j => (i,j) ∈ g (.inl i)
  have hdA : ∀ ⦃i j⦄, D i j → A i j := by
    intro i j hij
    exact (mem_filter.mp (hg (.inl i) hij)).2.1
  have hr : row D = c := by
    funext i
    let f := fun j : V => (i,j)
    have hi : Function.Injective f := fun _ _ hh => congrArg Prod.snd hh
    have he : (univ.filter (D i)).image f = g (.inl i) := by
      ext ⟨x,y⟩
      constructor
      · intro hx
        obtain ⟨v,hv,hxy⟩ := mem_image.mp hx
        simpa only [← hxy] using (show f v ∈ g (.inl i) from (mem_filter.mp hv).2)
      · intro hx
        have hi' : x = i := (mem_filter.mp (hg _ hx)).2.2
        subst x
        exact mem_image.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,hx⟩,rfl⟩
    have heq := congrArg Finset.card he
    rw [card_image_of_injective _ hi,hn] at heq
    refine Eq.trans ?_ (show _ = c i from heq)
    unfold row
    apply congrArg Finset.card
    ext x
    simp
  have hu : ∀ j, col D j ≤ c j := by
    intro j
    let f := fun i : V => (i,j)
    have hi : Function.Injective f := fun _ _ hh => congrArg Prod.fst hh
    have hs : (univ.filter (flip D j)).image f ∪ g (.inr j) ⊆
        (univ.filter (flip A j)).image f := by
      intro x hx
      rcases mem_union.mp hx with hl|hr'
      · obtain ⟨i,hm,rfl⟩ := mem_image.mp hl
        exact mem_image_of_mem f (mem_filter.mpr ⟨mem_univ _,hdA (mem_filter.mp hm).2⟩)
      · obtain ⟨x,y⟩ := x
        have hy : y = j := (mem_filter.mp (hg _ hr')).2.2
        subst y
        exact mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp (hg _ hr')).2.1⟩,rfl⟩
    have hdis : Disjoint ((univ.filter (flip D j)).image f) (g (.inr j)) := by
      apply disjoint_left.mpr
      intro x hx hx'
      obtain ⟨i,hm,rfl⟩ := mem_image.mp hx
      exact disjoint_left.mp (hd (.inl i) (.inr j) (by simp)) (mem_filter.mp hm).2 hx'
    have hq := card_le_card hs
    rw [card_union_of_disjoint hdis,card_image_of_injective _ hi,card_image_of_injective _ hi,hn] at hq
    change col D j + (col A j - c j) ≤ col A j at hq
    omega
  refine ⟨D,hdA,hr,?_⟩
  funext i
  by_contra hi
  have lt := sum_lt_sum (s := univ) (fun j _ => hu j)
    ⟨i,mem_univ i,lt_of_le_of_ne (hu i) hi⟩
  rw [←totals,hr] at lt
  exact lt_irrefl _ lt

#print axioms directed
end
end FixedTotals
