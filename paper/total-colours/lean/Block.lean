import Tickets
namespace ClackyTLIR.Split
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V]
set_option maxHeartbeats 2500000


theorem assign_blocks {I P R C : Type*} [Finite I] [DecidableEq P] [DecidableEq R]
    (E : I → Finset P) (tag : P → R) (F : R → Finset P) (color : I → C)
    (low : ∀ i, 4 ≤ (E i).card)
    (unique : ∀ i j e, e ∈ E i → e ∈ E j → i=j)
    (cover : ∀ i e, e ∈ E i → e ∈ F (tag e))
    (group : ∀ i j e f, e ∈ E i → f ∈ E j → tag e=tag f → color i=color j)
    (D : C → Finset R) (limit : ∀ r, (D r).card ≤ 3)
    (high : ∀ i e, e ∈ E i → (F (tag e)).card ≤ 4 + if tag e ∈ D (color i) then 1 else 0) :
    ∃ f : I → P, (∀ i, f i ∈ E i) ∧ Function.Injective (fun i => tag (f i)) := by
  classical
  have localPick (r : C) : ∃ f : {i : I // color i=r} → P,
      (∀ i, f i ∈ E i.val) ∧ Function.Injective (fun i => tag (f i)) :=
    claim_assignment (fun i => E i.val) tag F (fun i => low i.val)
      (fun i j e h h' => Subtype.ext (unique i.val j.val e h h'))
      (fun i e h => cover i.val e h) (D r) (limit r) (by
        intro i e he
        have h := high i.val e he
        rwa [i.property] at h)
  choose f hf hi using localPick
  let g (i : I) := f (color i) ⟨i,rfl⟩
  have hg (i : I) : g i ∈ E i := hf _ _
  have change (i : I) {r : C} (he : color i=r) : g i=f r ⟨i,he⟩ := by subst r;rfl
  refine ⟨g,hg,?_⟩
  intro i j he
  change tag (g i) = tag (g j) at he
  have hh := group _ _ _ _ (hg i) (hg j) he
  rw [change i hh,change j rfl] at he
  exact congrArg Subtype.val (hi _ he)

variable {G : SimpleGraph V} {p : V → ℕ} {c : V → V}

local notation "K" => parityBad G p
local notation "O" => parityOptionalHost G p
local notation "H" => paritySameGraph G

def offered (G : SimpleGraph V) (p : V → ℕ) (e : Ticket V) :=
  p e.1.1=1 ∧ 1 ≤ dg (parityBad G p) e.1.1 ∧
   (parityOptionalHost G p).Adj e.1.1 e.1.2 ∧
   free (parityBad G p) (parityOptionalHost G p) e.1.2

lemma head_three (hc : GoodCut G p) (v : V) (hv : p v=1) (hm : 1 ≤ dg K v) :
    3 ≤ dg H v := by
  rw [parity_partition G p];have := hc.strict v hv;omega

lemma key_color (hc : GoodCut G p) (hb : ColourBlocks H c) {e : Ticket V}
    (he : offered G p e) (hn : dg K e.1.2 ≠ 0) (v) (hv : v ∈ key K O e.1.2) :
    c e.1.1 = c v := by
  have hd : 3 ≤ dg H e.1.2 := by
    have h : dg K e.1.2 < dg O e.1.2 := he.2.2.2
    rw [parity_partition G p];omega
  have ho := he.2.2.1
  have hh := hb _ _ ⟨ho.1,ho.2.2⟩ (head_three hc _ he.1 he.2.1) hd
  rcases mem_insert.mp hv with rfl|ha
  · exact hh
  obtain ⟨ha,_,hn⟩ := mem_filter.mp ha
  have ht := ((K).mem_neighborFinset _ _).mp ha
  apply hh.trans
  exact hb _ _ ⟨ht.1,ht.2.2⟩ hd (by rw [parity_partition G p,hn.1,hn.2])

theorem together (hc : GoodCut G p) (hb : ColourBlocks H c) {e f : Ticket V}
    (he : offered G p e) (hf : offered G p f) (ht : ticketTag K O e=ticketTag K O f) :
    c e.1.1 = c f.1.1 := by
  unfold ticketTag at ht
  split_ifs at ht with a b b
  · rw [Sum.inr.inj ht]
  have hi := Sum.inl.inj ht
  exact (key_color hc hb he a _ (key_mem _ _ _)).trans
    (key_color hc hb hf b _ (by rw [←hi]; exact key_mem _ _ _)).symm


def extraSlots (G : SimpleGraph V) (p : V → ℕ) (c : V → V) (r : V) : Finset (Slot V) :=
  ((heavy (parityBad G p) (parityOptionalHost G p) p).filter fun i => c i=r).image fun i => Sum.inl {i}

lemma extra_bound (hc : GoodCut G p) (ht : ByBlock H c) (r : V) :
    (extraSlots G p c r).card ≤ 3 :=
  card_image_le.trans (heavy_bound hc ht r)

theorem local_bank (hc : GoodCut G p) (hb : ColourBlocks H c) {e : Ticket V}
    (he : offered G p e) :
    (bank K O p (ticketTag K O e)).card ≤
      4 + if ticketTag K O e ∈ extraSlots G p c (c e.1.1) then 1 else 0 := by
  apply (bank_bound hc e).trans
  by_cases h : ticketTag K O e ∈ exceptions K O p
  · have hm : ticketTag K O e ∈ extraSlots G p c (c e.1.1) := by
      obtain ⟨i,hi,hh⟩ := mem_image.mp h
      refine mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,?_⟩,hh⟩
      unfold ticketTag at hh
      split at hh
      · contradiction
      rename_i hn
      exact (key_color hc hb he hn i (by rw [←Sum.inl.inj hh];simp)).symm
    rw [ite_eq_left h,ite_eq_left hm]
  rw [ite_eq_right h]
  omega

#print axioms assign_blocks
#print axioms together
#print axioms local_bank
end
end ClackyTLIR.Split
