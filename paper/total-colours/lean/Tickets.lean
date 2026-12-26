import Cluster
namespace ClackyTLIR.Split
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V]
set_option maxHeartbeats 2500000

abbrev Ticket (V : Type*) := (V × V) × Bool
abbrev Slot (V : Type*) := Finset V ⊕ (V × V)

def ticketTag (K O : SimpleGraph V) (e : Ticket V) : Slot V :=
  if dg K e.1.2 = 0 then Sum.inr e.1 else Sum.inl (key K O e.1.2)

def bonus (K O : SimpleGraph V) (p : V → ℕ) (r : Finset V) :=
  (pool O r).filter fun e => scant K O p e.1 e.2

def bank (K O : SimpleGraph V) (p : V → ℕ) : Slot V → Finset (Ticket V)
  | .inr e => ({e} : Finset (V × V)).product univ
  | .inl r => ((pool O r).product {false}) ∪ ((bonus K O p r).product {true})

lemma ticket_issued {K O : SimpleGraph V} {p : V → ℕ} {e : Ticket V}
    (ho : O.Adj e.1.1 e.1.2) (he : e.2=true → scant K O p e.1.1 e.1.2) :
    e ∈ bank K O p (ticketTag K O e) := by
  unfold ticketTag
  split
  · exact mem_product.mpr ⟨mem_singleton_self _,mem_univ _⟩
  have hp : e.1 ∈ pool O (key K O e.1.2) := pool_mem _ _ ho
  cases h : e.2
  · exact mem_union_left _ (mem_product.mpr ⟨hp,mem_singleton.mpr h⟩)
  exact mem_union_right _ (mem_product.mpr ⟨mem_filter.mpr ⟨hp,he h⟩,mem_singleton.mpr h⟩)

def exceptions (K O : SimpleGraph V) (p : V → ℕ) : Finset (Slot V) :=
  (heavy K O p).image fun i => Sum.inl {i}

lemma bonus_room {K O : SimpleGraph V} (p : V → ℕ)
    (rare : ∀ u w, scant K O p u w → 1 ≤ dg K w → dg O w = 3 ∧
      ∀ v, scant K O p v w → u=v ∨ K.Adj u v)
    (small : ∀ a, p a=1 → dg K a ≤ 1)
    (h : ∀ i, dg K i + dg O i ≤ 4)
    (v : V) (hv : 1 ≤ dg K v) :
    (pool O (key K O v)).card + (bonus K O p (key K O v)).card ≤
      4 + if Sum.inl (key K O v) ∈ exceptions K O p then 1 else 0 := by
  let r := key K O v
  rcases (bonus K O p r).eq_empty_or_nonempty with hi|⟨⟨a,b⟩,hi⟩
  · change (pool O r).card+(bonus K O p r).card ≤ 4 + _
    rw [hi,card_empty,add_zero]
    exact (pool_bound h v).trans (Nat.le_add_right _ _)
  obtain ⟨hm,hs⟩ := mem_filter.mp hi
  obtain ⟨w,hw,h1⟩ := mem_biUnion.mp hm
  obtain ⟨_,_,he⟩ := mem_image.mp h1
  have he' : w=b := (Prod.mk.inj he).2
  subst w
  change scant K O p a b at hs
  have heq : b=v := by
    rcases mem_insert.mp hw with h'|h'
    · exact h'
    have hn : narrow K O b := (mem_filter.mp h').2.2
    have := rare _ _ hs hn.1.ge
    exact False.elim (by have := hn.2;omega)
  subst b
  obtain ⟨ho,hu⟩ := rare _ _ hs hv
  have hr : key K O v={v} := by
    have hn : ¬ narrow K O v := fun hh => by have := hh.2;omega
    simp [key,hn]
  rw [hr]
  have key2 {e : V × V} (he : e ∈ pool O {v}) : e.2=v := by
    obtain ⟨z,hz,hx⟩ := mem_biUnion.mp he
    obtain ⟨u,_,rfl⟩ := mem_image.mp hx
    exact mem_singleton.mp hz
  have aux {e : V × V} (ht : e ∈ bonus K O p {v}) : scant K O p e.1 v ∧ e.2 = v := by
    obtain ⟨h3,h4⟩ := mem_filter.mp ht
    have h5 := key2 h3
    rw [h5] at h4
    exact ⟨h4,h5⟩
  have h2 : (bonus K O p {v}).card ≤ 1 + if Sum.inl ({v} : Finset V) ∈ exceptions K O p then 1 else 0 := by
    by_cases h' : ∃ u, scant K O p u v ∧ a ≠ u
    · obtain ⟨u,hz,hn⟩ := h'
      have hx := (hu u hz).resolve_left hn
      have hd : Sum.inl ({v} : Finset V) ∈ exceptions K O p :=
        mem_image.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,hv,a,u,hs,hz,hn⟩,rfl⟩
      rw [ite_eq_left hd]
      have sub : bonus K O p {v} ⊆ {(a,v),(u,v)} := by
        intro e he
        obtain ⟨he1,he2⟩ := aux he
        rcases hu _ he1 with h'|h'
        · exact mem_insert.mpr (.inl (Prod.ext h'.symm he2))
        exact mem_insert.mpr (.inr (mem_singleton.mpr (Prod.ext (sole (small a hs.1) h' hx) he2)))
      exact (card_le_card sub).trans (by simp [hn])
    apply le_trans _ (Nat.le_add_right _ _)
    apply card_le_one.mpr
    intro x hx y hy
    have eq {e} (hh : e ∈ bonus K O p {v}) : (a,v) = e :=
      Prod.ext (Classical.byContradiction fun hne => h' ⟨_,(aux hh).1,hne⟩) (aux hh).2.symm
    exact (eq hx).symm.trans (eq hy)
  have h3 : (pool O {v}).card ≤ 3 := by
    rw [pool,singleton_biUnion,←ho,dg_eq,←card_neighborFinset_eq_degree]
    exact card_image_le
  omega

lemma bank_bound {G : SimpleGraph V} {p : V → ℕ} (hc : GoodCut G p) (e : Ticket V) :
    let K := parityBad G p
    let O := parityOptionalHost G p
    (bank K O p (ticketTag K O e)).card ≤ 4 + if ticketTag K O e ∈ exceptions K O p then 1 else 0 := by
  dsimp only
  unfold ticketTag
  split
  · apply le_trans _ (Nat.le_add_right _ _)
    simp [bank]
  rename_i h
  rw [bank]
  apply (card_union_le _ _).trans
  rw [show ∀ (s : Finset (V × V)) (i : Bool), (s.product {i}).card=s.card by intros;simp,show ∀ (s : Finset (V × V)) (i : Bool), (s.product {i}).card=s.card by intros;simp]
  exact bonus_room p (fun u v hh hm => ⟨(hc.rare u v hh hm).1,
    fun w hw => ((hc.rare u v hh hm).2 w hw).imp_right And.left⟩) hc.small hc.four _ (Nat.one_le_iff_ne_zero.mpr h)

#print axioms bank_bound
#print axioms ticket_issued
end
end ClackyTLIR.Split
