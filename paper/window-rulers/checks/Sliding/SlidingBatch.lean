import SlidingAll
import Mathlib.Data.Finset.Card

/-! The same choices work on every subbatch and reserve the omitted targets. -/
namespace PrimePairSieve.Sparse.Sliding

open Finset

def inside (lo hi s t : ℕ) : Prop :=
  Even t ∧ 2*lo ≤ t ∧ t < 2*hi ∧ s ≤ t ∧ t ≤ s+46

def ends (p q : ℕ → ℕ) (T : Finset ℕ) : Finset ℕ := T.image p ∪ T.image q

def valid (p q : ℕ → ℕ) (T : Finset ℕ) : Prop :=
  (∀ t ∈ T, (p t).Prime ∧ (q t).Prime ∧ p t+q t=t ∧ p t < 32768) ∧
  (ends p q T).card = 2*T.card ∧
  (∀ a ∈ ends p q T, ∀ b ∈ ends p q T, ∀ c ∈ ends p q T, ∀ d ∈ ends p q T,
    a+b = c+d → (a=c ∧ b=d) ∨ (a=d ∧ b=c))

def reserves (lo hi s : ℕ) (p q : ℕ → ℕ) (T : Finset ℕ) : Prop :=
  ∀ t, inside lo hi s t → t ∉ T →
    ∀ a ∈ ends p q T, ∀ b ∈ ends p q T, a+b ≠ t

variable {lo hi s : ℕ} {f : ℕ → ℕ} {T : Finset ℕ}

theorem Uniform.batch (h : Uniform lo hi f) (hs : 2*lo ≤ s)
    (hT : ∀ t ∈ T, inside lo hi s t) :
    valid f (fun i => f (i+1)) T ∧ reserves lo hi s f (fun i => f (i+1)) T := by
  let q (i : ℕ) := f (i+1)
  have both (t : ℕ) (ht : inside lo hi s t) :
      (f t).Prime ∧ (q t).Prime ∧ f t+q t=t ∧ f t < 32768 := by
    obtain ⟨⟨x,hx⟩,hl,hu,_,_⟩ := ht
    have hp := h.pairs x (by omega) (by omega)
    rw [show 2*x=t by omega] at hp
    exact ⟨hp.1,hp.2.1,hp.2.2.1.trans (by omega),hp.2.2.2.1⟩
  have fits (t : ℕ) (ht : inside lo hi s t) :
      inWindow (2*hi) s t ∧ inWindow (2*hi) s (t+1) := by
    obtain ⟨⟨x,hx⟩,_,hu,hl,hr⟩ := ht
    unfold inWindow
    omega
  have pick (y : ℕ) (hy : y ∈ ends f q T) :
      ∃ t ∈ T, ∃ i, (i=t ∨ i=t+1) ∧ inWindow (2*hi) s i ∧ f i=y := by
    rcases mem_union.mp hy with h1 | h1
    · obtain ⟨t,ht,rfl⟩ := mem_image.mp h1
      exact ⟨t,ht,t,Or.inl rfl,(fits t (hT t ht)).1,rfl⟩
    · obtain ⟨t,ht,rfl⟩ := mem_image.mp h1
      exact ⟨t,ht,t+1,Or.inr rfl,(fits t (hT t ht)).2,rfl⟩
  have joint := h.sums s hs
  have injective (i j : ℕ) (hi' : inWindow (2*hi) s i) (hj' : inWindow (2*hi) s j)
      (he : f i = f j) : i=j :=
    (joint i i j j hi' hi' hj' hj' (by rw [he])).elim And.left And.left
  refine ⟨⟨fun t ht => both t (hT t ht),?_,?_⟩,?_⟩
  · have fp : Set.InjOn f T := by
      intro i hi' j hj'
      exact injective i j (fits i (hT i hi')).1 (fits j (hT j hj')).1
    have fq : Set.InjOn q T := by
      intro i hi' j hj' e
      exact Nat.succ.inj (injective (i+1) (j+1)
        (fits i (hT i hi')).2 (fits j (hT j hj')).2 e)
    have dis : Disjoint (T.image f) (T.image q) := by
      apply disjoint_left.mpr
      intro y hy hz
      obtain ⟨a,ha,hya⟩ := mem_image.mp hy
      obtain ⟨b,hb,hyb⟩ := mem_image.mp hz
      have eq := injective a (b+1) (fits a (hT a ha)).1
        (fits b (hT b hb)).2 (hya.trans hyb.symm)
      obtain ⟨x,hx⟩ := (hT a ha).1
      obtain ⟨y,hy'⟩ := (hT b hb).1
      omega
    change (T.image f ∪ T.image q).card = _
    rw [card_union_of_disjoint dis, card_image_of_injOn fp, card_image_of_injOn fq, two_mul]
  · intro a ha b hb c hc d hd he
    obtain ⟨_,_,i,_,hi',rfl⟩ := pick a ha
    obtain ⟨_,_,j,_,hj',rfl⟩ := pick b hb
    obtain ⟨_,_,k,_,hk',rfl⟩ := pick c hc
    obtain ⟨_,_,l,_,hl',rfl⟩ := pick d hd
    rcases joint i j k l hi' hj' hk' hl' he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp
  · intro t ht hne a ha b hb he
    obtain ⟨r,hr,i,hri,hi',rfl⟩ := pick a ha
    obtain ⟨_,_,j,_,hj',rfl⟩ := pick b hb
    have hem : f i + f j = f t + f (t+1) := he.trans (both t ht).2.2.1.symm
    have eq := joint i j t (t+1) hi' hj' (fits t ht).1 (fits t ht).2 hem
    obtain ⟨x,hx⟩ := (hT r hr).1
    obtain ⟨y,hy⟩ := ht.1
    exact hne ((show r=t by omega) ▸ hr)

/-- One family simultaneously works on every short batch and every subbatch. -/
theorem reserved24 :
    ∃ p q, ∀ s, 65536 ≤ s → ∀ T : Finset ℕ, (∀ t ∈ T, inside 32768 262144 s t) →
      valid p q T ∧ reserves 32768 262144 s p q T := by
  obtain ⟨f,h⟩ := all24
  exact ⟨f,fun i => f (i+1),fun _ hs _ hT => h.batch hs hT⟩

#print axioms Uniform.batch
#print axioms reserved24

end PrimePairSieve.Sparse.Sliding
