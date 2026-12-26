import Entry389

/-! Directed representations of simple auxiliary graphs. -/
open Finset
namespace WoW389.Lottery
noncomputable section
abbrev Net (V : Type) := Finset (V × V)
variable {V : Type} [DecidableEq V]

def simple (H : Net V) := ∀ e ∈ H, e.swap ∉ H
def ports (H : Net V) (v : V) := H.filter fun e => e.1 = v ∨ e.2 = v
def degree (H : Net V) (v : V) := (ports H v).card
def arcs (H : Net V) (A : Finset V) := H.filter fun e => e.1 ∈ A ∧ e.2 ∈ A
def count (H : Net V) (A : Finset V) := (arcs H A).card
def nbr (H : Net V) (v : V) :=
  ((H.filter fun e => e.1 = v).image Prod.snd) ∪ ((H.filter fun e => e.2 = v).image Prod.fst)
def chain (H : Net V) := simple H ∧ ∀ v, degree H v ≤ 2

theorem mem_nbr {H : Net V} {u v : V} : u ∈ nbr H v ↔ (v,u) ∈ H ∨ (u,v) ∈ H := by
  simp [nbr,Prod.exists]

theorem nbr_symm {H : Net V} {u v : V} : u ∈ nbr H v ↔ v ∈ nbr H u := by
  rw [mem_nbr,mem_nbr,or_comm]

omit [DecidableEq V] in
theorem simple.ne {H : Net V} (h : simple H) {u v : V} (he : (u,v) ∈ H) : u ≠ v := by
  rintro rfl
  exact h _ he he

theorem simple.self {H : Net V} (h : simple H) (v : V) : v ∉ nbr H v :=
  fun e => h.ne ((mem_nbr.mp e).elim id id) rfl

omit [DecidableEq V] in
theorem simple.sub {H D : Net V} (h : simple H) (hd : D ⊆ H) : simple D :=
  fun e he h' => h e (hd he) (hd h')

theorem chain.sub {H D : Net V} (h : chain H) (hd : D ⊆ H) : chain D :=
  ⟨h.1.sub hd,fun v => (card_le_card (filter_subset_filter _ hd)).trans (h.2 v)⟩

theorem card_nbr {H : Net V} (h : simple H) (v : V) : (nbr H v).card = degree H v := by
  let f := fun e : V × V => if e.1 = v then e.2 else e.1
  have h1 : ∀ e ∈ ports H v, e = (v,f e) ∨ e = (f e,v) := by
    rintro ⟨x,y⟩ he
    obtain ⟨he,hxy⟩ := mem_filter.mp he
    simp only [f] at *
    split
    next hx => simp [hx]
    next hx => simp [hxy.resolve_left hx]
  have he : ∀ e ∈ ports H v, (v,f e) ∈ H ∨ (f e,v) ∈ H := by
    intro e hz
    have hm := (mem_filter.mp hz).1
    rcases h1 e hz with h'|h'
    · left; rwa [h'] at hm
    · right; rwa [h'] at hm
  symm
  refine card_bij (fun e _ => f e) (fun e hp => mem_nbr.mpr (he _ hp)) ?_ ?_
  · intro e he d hd hfd
    have hm := (mem_filter.mp he).1
    have hn := (mem_filter.mp hd).1
    have h2 := h1 d hd
    rw [← hfd] at h2
    rcases h1 e he with h'|h' <;> rcases h2 with h''|h''
    · exact h'.trans h''.symm
    · exfalso
      rw [h'] at hm; rw [h''] at hn
      exact h _ hm hn
    · exfalso
      rw [h'] at hm; rw [h''] at hn
      exact h _ hm hn
    · exact h'.trans h''.symm
  · intro u hu
    rcases mem_nbr.mp hu with e|e
    · exact ⟨(v,u),mem_filter.mpr ⟨e,Or.inl rfl⟩,by simp [f]⟩
    · exact ⟨(u,v),mem_filter.mpr ⟨e,Or.inr rfl⟩,by simp [f,h.ne e]⟩

theorem nbr_arcs (H : Net V) {A : Finset V} {v : V} (hv : v ∈ A) :
    nbr (arcs H A) v = nbr H v ∩ A := by
  ext u
  simp only [mem_nbr,arcs,mem_filter,mem_inter,hv]
  tauto

theorem count_insert {H : Net V} (hs : simple H) {A : Finset V} {v : V} (hv : v ∉ A) :
    count H (insert v A) = count H A + (nbr H v ∩ A).card := by
  let D := arcs H (insert v A)
  have hd : simple D := hs.sub (filter_subset _ _)
  have he : nbr D v = nbr H v ∩ A := by
    rw [nbr_arcs H (mem_insert_self _ _)]
    ext u
    simp
    grind [simple.self]
  have hD : Disjoint (arcs H A) (ports D v) := by
    apply disjoint_left.mpr
    intro e h1 h2
    obtain ⟨_,ha,hb⟩ := mem_filter.mp h1
    rcases (mem_filter.mp h2).2 with hx|hx <;> grind
  have hE : arcs H A ∪ ports D v = D := by
    ext e
    unfold D
    simp only [mem_union,ports,arcs,mem_filter,mem_insert]
    tauto
  rw [← he,card_nbr hd,count,count,degree,← card_union_of_disjoint hD,hE]

theorem count_more {H : Net V} {x y : V} (he : (x,y) ∉ H) (A : Finset V) :
    count (insert (x,y) H) A =
      count H A + if x ∈ A ∧ y ∈ A then 1 else 0 := by
  unfold count arcs
  rw [filter_insert]
  split
  · rw [card_insert_of_notMem (by simp [he])]
  · simp

theorem degree_more {H : Net V} {x y : V} (he : (x,y) ∉ H) (v : V) :
    degree (insert (x,y) H) v =
      degree H v + if x = v ∨ y = v then 1 else 0 := by
  unfold degree ports
  rw [filter_insert]
  split
  · rw [card_insert_of_notMem (by simp [he])]
  · simp

#print axioms count_insert
end
end WoW389.Lottery
