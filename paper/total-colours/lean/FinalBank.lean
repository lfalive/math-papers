import Advance
namespace ClackyTLIR.Split
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V]
set_option maxHeartbeats 2500000


def Settled (G : SimpleGraph V) (p : V → ℕ) (P W : Finset V) :=
  ∀ u v w, ¬ Forced G p P W u v w

def finalBonus (K O : SimpleGraph V) (P W : Finset V) (r : Finset V) :=
  (pool O r).filter fun e => pointed K O P W e.1 e.2

def finalBank (K O : SimpleGraph V) (P W : Finset V) : Slot V → Finset (Ticket V)
  | .inr e => ({e} : Finset (V × V)).product univ
  | .inl r => ((pool O r).product {false}) ∪ ((finalBonus K O P W r).product {true})

lemma final_issued {K O : SimpleGraph V} {P W : Finset V} {e : Ticket V}
    (ho : O.Adj e.1.1 e.1.2) (he : e.2=true → pointed K O P W e.1.1 e.1.2) :
    e ∈ finalBank K O P W (ticketTag K O e) := by
  unfold ticketTag
  split
  · exact mem_product.mpr ⟨mem_singleton_self _,mem_univ _⟩
  have hp : e.1 ∈ pool O (key K O e.1.2) := pool_mem _ _ ho
  cases h : e.2
  · exact mem_union_left _ (mem_product.mpr ⟨hp,mem_singleton.mpr h⟩)
  exact mem_union_right _ (mem_product.mpr ⟨mem_filter.mpr ⟨hp,he h⟩,mem_singleton.mpr h⟩)

lemma final_room {K O : SimpleGraph V} (P W : Finset V)
    (rare : ∀ u w, pointed K O P W u w → 1 ≤ dg K w → dg O w = 3 ∧
      ∀ v, pointed K O P W v w → u=v)
    (h : ∀ i, dg K i + dg O i ≤ 4)
    (v : V) (hv : 1 ≤ dg K v) :
    (pool O (key K O v)).card + (finalBonus K O P W (key K O v)).card ≤ 4 := by
  let r := key K O v
  rcases (finalBonus K O P W r).eq_empty_or_nonempty with hi|⟨⟨a,b⟩,hi⟩
  · change (pool O r).card+(finalBonus K O P W r).card ≤ 4
    rw [hi,card_empty,add_zero]
    exact pool_bound h v
  obtain ⟨hm,hs⟩ := mem_filter.mp hi
  obtain ⟨w,hw,h1⟩ := mem_biUnion.mp hm
  obtain ⟨_,_,he⟩ := mem_image.mp h1
  have he' : w=b := (Prod.mk.inj he).2
  subst w
  change pointed K O P W a b at hs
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
  have h2 : (finalBonus K O P W {v}).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    have aux {e : V × V} (ht : e ∈ finalBonus K O P W {v}) : (a,v)=e := by
      obtain ⟨h3,h4⟩ := mem_filter.mp ht
      have h5 := key2 h3
      rw [h5] at h4
      exact Prod.ext (hu _ h4) h5.symm
    exact (aux hx).symm.trans (aux hy)
  have h3 : (pool O {v}).card ≤ 3 := by
    rw [pool,singleton_biUnion,←ho,dg_eq,←card_neighborFinset_eq_degree]
    exact card_image_le
  omega

lemma final_bound {G : SimpleGraph V} {p : V → ℕ} {P W : Finset V}
    (hs : StateCut G p P W) (hc : GoodCut G p) (ht : Settled G p P W) (e : Ticket V) :
    let K := parityBad G p
    let O := parityOptionalHost G p
    (finalBank K O P W (ticketTag K O e)).card ≤ 4 := by
  dsimp only
  unfold ticketTag
  split
  · simp [finalBank]
  rename_i h
  rw [finalBank]
  apply (card_union_le _ _).trans
  rw [show ∀ (s : Finset (V × V)) (i : Bool), (s.product {i}).card=s.card by intros;simp,show ∀ (s : Finset (V × V)) (i : Bool), (s.product {i}).card=s.card by intros;simp]
  apply final_room P W _ hc.four _ (Nat.one_le_iff_ne_zero.mpr h)
  intro u w hu hw
  refine ⟨(hs.wide hc hu hw).2,fun v hv => ?_⟩
  exact (hs.unique_point hc hu hv hw).resolve_right (fun he => ht u v w ⟨he,hu,hv,hw⟩)


#print axioms final_bound
#print axioms final_issued
end
end ClackyTLIR.Split
