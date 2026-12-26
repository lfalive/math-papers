import Middle
namespace ClackyTLIR.Split
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V]
set_option maxHeartbeats 2500000

open Stars
variable {G R : SimpleGraph V} {p : V → ℕ} {J : V → Finset V}

def Active (G : SimpleGraph V) (p : V → ℕ) (x : V → ℕ) :=
  ∀ u, p u=1 → 1 ≤ dg (parityBad G p) u →
    (options (parityBad G p) (parityOptionalHost G p) u).card=0 →
    ∃ i, (parityOptionalHost G p).Adj u i ∧ dg (parityBad G p) i=2 ∧ x i=1

theorem activate (hc : GoodCut G p) (hr : R ≤ parityBad G p) {x : V → ℕ} (hx : Live G p R x) :
    ∃ y, Live G p R y ∧ (∀ i, dg (parityBad G p) i ≤ 1 → y i=x i) ∧ Active G p y := by
  classical
  let K := parityBad G p
  let mark (z : V → ℕ) := univ.filter (fun i => z i = 1)
  let keep (z : V → ℕ) := ∀ i, dg K i ≤ 1 → z i=x i
  let C := (univ : Finset (Finset V)).filter fun S =>
    ∃ z, Live G p R z ∧ keep z ∧ mark z=S
  have hc' : C.Nonempty := ⟨mark x,mem_filter.mpr ⟨mem_univ _,x,hx,fun _ _ => rfl,rfl⟩⟩
  obtain ⟨S,hS,hmax⟩ := exists_max_image C Finset.card hc'
  obtain ⟨y,hy,hm,rfl⟩ := (mem_filter.mp hS).2
  refine ⟨y,hy,hm,?_⟩
  intro u hu hk he
  obtain ⟨a,b,c,h⟩ := hc.ring u hu hk he
  by_contra! hn
  have hna := hn a h.ua (ring_deg hc h.bc.ne h.ab h.ac).1
  have hnb := hn b h.ub (ring_deg hc h.ac.ne h.ab.symm h.bc).1
  have hnc := hn c h.uc (ring_deg hc h.ab.ne h.ac.symm h.bc.symm).1
  obtain ⟨z,hz,ht,hmove⟩ := switch3 hc hr hy h
  have hkeep : keep z := by
    intro i hi
    have hh := hm i hi
    change dg (parityBad G p) i ≤ 1 at hi
    rcases hmove i with h'|⟨h',_⟩
    · exact h'.trans hh
    omega
  have hsub : mark y ⊆ mark z := by
    intro i hi
    obtain ⟨hi,he⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hi,(hmove i).elim (fun e => e.trans he) And.right⟩
  have eq := eq_of_subset_of_card_le hsub (hmax (mark z)
    (mem_filter.mpr ⟨mem_univ _,z,hz,hkeep,rfl⟩))
  have back (i) (hi : z i=1) : y i=1 :=
    (mem_filter.mp (show i ∈ mark y by rw [eq];exact mem_filter.mpr ⟨mem_univ _,hi⟩)).2
  exact ht.elim (fun h' => hna (back _ h'))
    (Or.rec (fun h' => hnb (back _ h')) (fun h' => hnc (back _ h')))

#print axioms activate
end
end ClackyTLIR.Split
