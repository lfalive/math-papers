import Boxes
import Mathlib.Data.Fintype.Pigeonhole
namespace FixedTotals
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V]
set_option maxHeartbeats 1700000

def single (D : Mat V) (v w : V) := D v w ∧ ¬ D w v

lemma follow {D : Mat V} (he : row D = col D) {x v : V} (h : single D x v) :
    ∃ w, single D v w := by
  by_contra! hn
  have hs : univ.filter (D v) ⊂ univ.filter (flip D v) := by
    constructor
    · intro w hw
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      by_contra hc
      exact hn w ⟨(mem_filter.mp hw).2,hc⟩
    · intro hh
      exact h.2 (mem_filter.mp (hh (mem_filter.mpr ⟨mem_univ x,h.1⟩))).2
  exact (Nat.ne_of_lt (card_lt_card hs)) (congrFun he v)

def nxt (m i : ℕ) := if i+1=m then 0 else i+1
def prv (m i : ℕ) := if i=0 then m-1 else i-1

structure Circuit (D : Mat V) where
  m : ℕ
  pos : 0 < m
  p : ℕ → V
  inj : ∀ ⦃i j⦄, i < m → j < m → p i = p j → i = j
  edge : ∀ ⦃i⦄, i < m → single D (p i) (p (nxt m i))

lemma hasCircuit {D : Mat V} (he : row D = col D) (hn : ¬Paired D) :
    Nonempty (Circuit D) := by
  unfold Paired at hn
  push Not at hn
  obtain ⟨x,y,hxy,hyx⟩ := hn
  let X := {v : V // ∃ w, single D w v}
  have hstep : ∀ v : X, ∃ w : X, single D v.val w.val := by
    rintro ⟨v,w,h⟩
    obtain ⟨z,hz⟩ := follow he h
    exact ⟨⟨z,v,hz⟩,hz⟩
  choose f hf using hstep
  let p : ℕ → X := Nat.rec ⟨y,x,hxy,hyx⟩ (fun _ v => f v)
  let q := fun i => (p i).val
  have hp : ∀ i, single D (q i) (q (i+1)) := fun i => hf (p i)
  have hh : ∃ b, ∃ a < b, q a = q b := by
    obtain ⟨u,v,huv,h⟩ := Finite.exists_ne_map_eq_of_infinite q
    rcases lt_or_gt_of_ne huv with hl|hl
    · exact ⟨v,u,hl,h⟩
    · exact ⟨u,v,hl,h.symm⟩
  let b := Nat.find hh
  obtain ⟨a,ha,hq⟩ := Nat.find_spec hh
  change a < b at ha
  change q a = q b at hq
  have hm : ∀ k < b, ¬ ∃ j < k, q j = q k := fun k hk => Nat.find_min hh hk
  refine ⟨⟨b-a,by omega,fun i => q (a+i),?_,?_⟩⟩
  · intro i j hi hj hij
    rcases lt_trichotomy i j with hl|hl|hl
    · exact (hm (a+j) (by omega) ⟨a+i,by omega,hij⟩).elim
    · exact hl
    · exact (hm (a+i) (by omega) ⟨a+j,by omega,hij.symm⟩).elim
  · intro i hi
    have hi' := hp (a+i)
    unfold nxt
    split
    · rw [show a+i+1=b by omega,←hq] at hi'
      exact hi'
    · exact hi'

#print axioms hasCircuit
end
end FixedTotals
