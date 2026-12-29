import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Union
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace RecurrentBasis.Cube

open Finset

structure Trial where
  support : Finset ℕ
  target : ℕ → Bool

def code (B : Finset ℕ) (i : ℕ) : Bool := decide (i ∈ B)

def hit (t : Trial) (b : ℕ → Bool) : Prop := ∀ i ∈ t.support, b i = t.target i

def write (t : Trial) (B : Finset ℕ) : Finset ℕ :=
  (B \ t.support) ∪ (t.support.filter fun i => t.target i = true)

lemma overwrite (t : Trial) (B : Finset ℕ) : hit t (code (write t B)) := by
  intro i hi
  cases e : t.target i <;> simp [code,write,hi,e]

lemma untouched (t : Trial) (B : Finset ℕ) {i : ℕ} (hi : i ∉ t.support) :
    code (write t B) i = code B i := by
  simp [code,write,hi]

noncomputable section
open scoped Classical

def misses (U I : Finset ℕ) (f : ℕ → Trial) :=
  U.powerset.filter fun B => ∀ i ∈ I, ¬ hit (f i) (code B)

variable {U I J : Finset ℕ} {f : ℕ → Trial} {i M : ℕ}

lemma fewer (h : I ⊆ J) : misses U J f ⊆ misses U I f := by
  intro B hB
  obtain ⟨hu,hb⟩ := mem_filter.mp hB
  exact mem_filter.mpr ⟨hu,fun j hj => hb j (h hj)⟩

lemma charge (hu : (f i).support ⊆ U) (hm : 2^(f i).support.card ≤ M)
    (hd : ∀ j ∈ I, Disjoint (f j).support (f i).support) :
    (misses U I f).card + M * (misses U (insert i I) f).card ≤ M * (misses U I f).card := by
  let X := misses U I f
  let Y := misses U (insert i I) f
  let W := (X \ Y) ×ˢ (f i).support.powerset
  let g (B : Finset ℕ) := (write (f i) B,B ∩ (f i).support)
  have step (B : Finset ℕ) (hb : B ∈ X) : g B ∈ W := by
    obtain ⟨hU,hI⟩ := mem_filter.mp hb
    apply mem_product.mpr
    refine ⟨mem_sdiff.mpr ⟨?_,?_⟩,mem_powerset.mpr inter_subset_right⟩
    · apply mem_filter.mpr
      refine ⟨mem_powerset.mpr ?_,?_⟩
      · intro x hx
        rcases mem_union.mp hx with hx|hx
        · exact mem_powerset.mp hU (mem_sdiff.mp hx).1
        exact hu (mem_filter.mp hx).1
      intro j hj he
      apply hI j hj
      intro x hx
      have hx' : x ∉ (f i).support := disjoint_left.mp (hd j hj) hx
      rw [← untouched (f i) B hx']
      exact he x hx
    intro he
    exact (mem_filter.mp he).2 i (mem_insert_self _ _) (overwrite _ _)
  have inj : Set.InjOn g X := by
    intro B _ C _ h
    have hl : write (f i) B = write (f i) C := congrArg Prod.fst h
    have hr : B ∩ (f i).support = C ∩ (f i).support := congrArg Prod.snd h
    ext x
    by_cases hx : x ∈ (f i).support
    · simpa [hx] using (show x ∈ B ∩ (f i).support ↔ x ∈ C ∩ (f i).support by rw [hr])
    simpa [write,hx] using (show x ∈ write (f i) B ↔ x ∈ write (f i) C by rw [hl])
  have hxy : Y ⊆ X := fewer (subset_insert _ _)
  have cap : X.card ≤ (X \ Y).card*M := by
    apply (card_le_card_of_injOn g step inj).trans
    rw [show W = _ from rfl, card_product,card_powerset]
    exact Nat.mul_le_mul_left _ hm
  have ht := card_sdiff_add_card_eq_card hxy
  change X.card+M*Y.card ≤ M*X.card
  calc
    _ ≤ (X \ Y).card*M+M*Y.card := Nat.add_le_add_right cap _
    _ = M * ((X \ Y).card + Y.card) := by ring
    _ = _ := by rw [ht]

def Sparse (L : Finset ℕ) (f : ℕ → Trial) : Prop :=
  ∀ a ∈ L, ∀ b ∈ L, a ≠ b → Disjoint (f a).support (f b).support

lemma pile {L : Finset ℕ}
    (hd : Sparse L f) (hu : ∀ j ∈ L, (f j).support ⊆ U)
    (hm : ∀ j ∈ L, 2^(f j).support.card ≤ M)
    (hl : I ⊆ L) (hj : J ⊆ L) (hij : Disjoint I J) :
    (J.card + M) * (misses U (I ∪ J) f).card ≤ M * (misses U I f).card := by
  induction J using Finset.induction_on with
  | empty => simp
  | @insert a J ha ih =>
    have ah := hj (mem_insert_self a J)
    have jl := (subset_insert a J).trans hj
    have hh := ih jl (Disjoint.mono_right (subset_insert a J) hij)
    have hd' (b : ℕ) (hb : b ∈ I ∪ J) : Disjoint (f b).support (f a).support := by
      refine hd b (union_subset hl jl hb) a ah ?_
      intro h
      subst b
      exact (mem_union.mp hb).elim (fun h => disjoint_left.mp hij h (mem_insert_self _ _)) ha
    have hc := charge (hu a ah) (hm a ah) hd'
    have hle : (misses U (insert a (I ∪ J)) f).card ≤ (misses U (I ∪ J) f).card :=
      card_le_card (fewer (subset_insert _ _))
    rw [card_insert_of_notMem ha,union_insert]
    apply le_trans _ hh
    have hlt := Nat.mul_le_mul_left J.card hle
    rw [add_mul,add_mul,one_mul,add_mul]
    omega

lemma blocks {L : Finset ℕ} (t : ℕ)
    (hd : Sparse L f) (hu : ∀ j ∈ L, (f j).support ⊆ U)
    (hm : ∀ j ∈ L, 2^(f j).support.card ≤ M)
    (hp : 0 < M) (ht : M*t ≤ L.card) :
    2^t * (misses U L f).card ≤ U.powerset.card := by
  induction t generalizing L with
  | zero =>
    rw [pow_zero,one_mul]
    exact card_le_card (filter_subset _ _)
  | succ t ih =>
    rw [Nat.mul_succ] at ht
    obtain ⟨J,hj,hc⟩ := exists_subset_card_eq (s := L) (n := M) (by omega)
    have hl : L \ J ⊆ L := sdiff_subset
    have hij : Disjoint (L \ J) J := disjoint_left.mpr fun _ h => (mem_sdiff.mp h).2
    have hh := pile hd hu hm hl hj hij
    rw [hc,sdiff_union_of_subset hj] at hh
    have hh' : 2 * (misses U L f).card ≤ (misses U (L \ J) f).card := by
      apply Nat.le_of_mul_le_mul_left _ hp
      rw [← mul_assoc,mul_two]
      exact hh
    have hd' : Sparse (L \ J) f :=
      fun a ha b hb => hd a (hl ha) b (hl hb)
    have hj' := card_sdiff_add_card_eq_card hj
    rw [pow_succ,mul_assoc]
    exact (Nat.mul_le_mul_left _ hh').trans
      (ih hd' (fun j h => hu j (hl h)) (fun j h => hm j (hl h)) (by omega))

end
end RecurrentBasis.Cube
