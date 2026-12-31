import ChLaw

open Finset
namespace ChainCount

variable {α : Type} [DecidableEq α] {L : ℕ}

def signed (u : α → Fin L → ℤ) (B : Finset α) (i : α) (x : Fin L) : ℤ :=
  if i ∈ B then u i x else -u i x

def both (v : Fin L → ℤ) : Finset ℤ :=
  (univ.image v) ∪ univ.image (fun x => -v x)

theorem plus_minus {v : Fin L → ℤ} (hv : Function.Injective v)
    (hp : ∀ x, 0 < v x) :
    (both v).card = 2*L ∧ ∀ g : ℤ → ℤ,
    ∑ z ∈ both v, g z = ∑ x, g (-v x) + ∑ x, g (v x) := by
  have hd : Disjoint (univ.image v) (univ.image (fun x => -v x)) := by
    rw [disjoint_left]
    intro a ha hb
    obtain ⟨x,_,rfl⟩ := mem_image.mp ha
    obtain ⟨y,_,he⟩ := mem_image.mp hb
    have := hp x
    have := hp y
    omega
  have hn : Function.Injective (fun x => -v x) := fun _ _ h => hv (neg_injective h)
  unfold both
  constructor
  · rw [card_union_of_disjoint hd,card_image_of_injective _ hv,card_image_of_injective _ hn,
        card_univ,Fintype.card_fin,two_mul]
  · intro g
    rw [sum_union hd,sum_image hv.injOn,sum_image hn.injOn,add_comm]

theorem signed_inj {u : α → Fin L → ℤ} (hu : ∀ i, Function.Injective (u i))
    (B : Finset α) (i : α) : Function.Injective (signed u B i) := by
  intro x y h
  by_cases hi : i ∈ B <;> simp [signed,hi] at h <;> exact hu i h

variable [Fintype α]

def sym (s : Finset α) (u : α → Fin L → ℤ) (y : ℤ) : ℤ :=
  ∑ B ∈ s.powerset, count s (signed u B) y

theorem sym_insert {s : Finset α} {i : α} (hi : i ∉ s)
    {u : α → Fin L → ℤ} (hu : Function.Injective (u i)) (hp : ∀ x, 0 < u i x)
    (y : ℤ) : L * sym (insert i s) u y = ∑ z ∈ both (u i), sym s u (y-z) := by
  have hm (B : Finset α) (hb : B ∈ s.powerset) : i ∉ B := fun he => hi (mem_powerset.mp hb he)
  have hcount (B : Finset α) (w : ℤ) :
      count s (signed u (insert i B)) w = count s (signed u B) w := by
    have h (z : α → Fin L) :
        ∑ j ∈ s, signed u (insert i B) j (z j) = ∑ j ∈ s, signed u B j (z j) := by
      refine sum_congr rfl fun j hj => ?_
      simp [signed, show j≠i by rintro rfl; exact hi hj]
    simp only [count,h]
  rw [(plus_minus hu hp).2]
  unfold sym
  rw [sum_powerset_insert hi,mul_add,mul_sum,mul_sum,
      sum_comm (s := (univ : Finset (Fin L))),sum_comm (s := (univ : Finset (Fin L)))]
  refine congrArg₂ (· + ·) (sum_congr rfl fun B hb => ?_) (sum_congr rfl fun B _ => ?_)
  · rw [count_insert hi]
    refine sum_congr rfl fun x _ => ?_
    rw [show signed u B i x = -u i x from ite_eq_right (hm _ hb)]
  · rw [count_insert hi]
    refine sum_congr rfl fun x _ => ?_
    rw [hcount, show signed u (insert i B) i x = u i x from ite_eq_left (mem_insert_self _ _)]

theorem sym_law {u : α → Fin L → ℤ} (hu : ∀ i, Function.Injective (u i))
    (hp : ∀ i x, 0 < u i x) (hl : 0 < L) (s : Finset α) :
    Law s.card (2*L) L (Fintype.card α - s.card) (sym s u) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [card_empty,Nat.sub_zero]
    refine ⟨_,atom (2*L),fun y => ?_⟩
    rw [sym,powerset_empty,sum_singleton,count_nil]
  | @insert i s hi ih =>
    have hs := (insert i s).card_le_univ
    rw [card_insert_of_notMem hi] at hs ⊢
    rw [show Fintype.card α-s.card=Fintype.card α-(s.card+1)+1 by omega] at ih
    exact ih.grow hl (plus_minus (hu i) (hp i)).1 (sym_insert hi (hu i) (hp i))

end ChainCount

#print axioms ChainCount.plus_minus
#print axioms ChainCount.signed_inj
#print axioms ChainCount.sym_insert
#print axioms ChainCount.sym_law
