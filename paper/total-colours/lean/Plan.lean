import Balance
namespace ClackyTLIR.Split
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V]
set_option maxHeartbeats 2500000

open Stars
variable {G R : SimpleGraph V} {p : V → ℕ} {J : V → Finset V}

structure Plan (G : SimpleGraph V) (p : V → ℕ) (J : V → Finset V) : Prop where
  valid : ∀ v w, w ∈ J v → p v = 0 ∧ (parityOptionalHost G p).Adj v w
  one : ∀ v, 1 ≤ dg (parityBad G p) v → (J v).card ≤ 1
  cover : ∀ v w, (parityBad G p).Adj v w → p v=1 → (∃ i, v ∈ J i) ∨ (∃ i, w ∈ J i)

theorem extend_plan (hc : GoodCut G p) (hj : Reserve G p J) {x : V → ℕ}
    (ha : Active G p x)
    (hi : ∀ v, 1 ≤ dg (parityBad G p) v → (J v).Nonempty →
      1 ≤ x v ∧ x v < dg (parityOptionalHost G p) v) :
    ∃ L, Plan G p L ∧ ∀ v, 1 ≤ dg (parityBad G p) v → (L v).Nonempty →
      1 ≤ x v ∧ x v < dg (parityOptionalHost G p) v := by
  classical
  let K := parityBad G p
  let O := parityOptionalHost G p
  let cand (i : V) := (O.neighborFinset i).filter fun u => p u=1 ∧ 1 ≤ dg K u
  let use (i : V) := dg K i=2 ∧ x i=1 ∧ (cand i).Nonempty
  let L (i : V) := if h : use i then {Classical.choose h.2.2} else J i
  have pick (i : V) (h : use i) :
      ∃ z, L i={z} ∧ O.Adj i z ∧ p z=1 ∧ 1 ≤ dg K z := by
    obtain ⟨hm,hz⟩ := mem_filter.mp (Classical.choose_spec h.2.2)
    exact ⟨_,dite_eq_left h,(O.mem_neighborFinset _ _).mp hm,hz⟩
  have old (i : V) (h : (J i).Nonempty) : L i=J i :=
    dite_eq_right (fun t => by
      have hm : dg K i ≤ 1 := marked_leaf hc hj h
      have he : dg K i=2 := t.1
      omega)
  have extra (u v : V) (he : K.Adj u v) (hu : p u=1) (h : (options K O u).card=0) :
      (∃ i, u ∈ L i) ∨ (∃ i, v ∈ L i) := by
    have hk := dg_pos_of_adj he
    obtain ⟨i,hoi,hki,hxi⟩ := ha u hu hk h
    have ht : use i := ⟨hki,hxi,u,mem_filter.mpr
      ⟨(O.mem_neighborFinset _ _).mpr hoi.symm,hu,hk⟩⟩
    obtain ⟨z,hz,hoz,hpz,hkz⟩ := pick i ht
    have hm : z ∈ L i := by simp [hz]
    rcases hc.shared u z i hu hpz hk hkz hoi hoz.symm hki.ge with rfl|hadj
    · exact .inl ⟨_,hm⟩
    exact .inr ⟨i,(sole (hc.small u hu) hadj he) ▸ hm⟩
  refine ⟨L,⟨?_,?_,?_⟩,?_⟩
  · intro i u h
    by_cases hh : use i
    · obtain ⟨z,hz,ho,hp,_⟩ := pick i hh
      rw [hz,mem_singleton] at h
      subst u
      have he : p i ≠ p z := ho.2.1
      have := hc.bits i
      exact ⟨by omega,ho⟩
    rw [show L i=J i from dite_eq_right hh] at h
    exact ⟨(hj.valid _ _ h).1,(hj.valid _ _ h).2.1⟩
  · intro i h
    by_cases hh : use i
    · obtain ⟨z,hz,_⟩ := pick i hh
      simp [hz]
    rw [show L i=J i from dite_eq_right hh]
    exact hj.one _ h
  · intro u v he hu
    rcases Nat.eq_zero_or_pos (options K O u).card with h|h
    · exact extra _ _ he hu h
    rcases Nat.eq_zero_or_pos (options K O v).card with h'|h'
    · exact (extra _ _ he.symm (he.2.1.symm.trans hu) h').symm
    rcases hj.cover u v he hu h h' with ⟨i,hx⟩|⟨i,hx⟩
    · exact .inl ⟨i,by rwa [old i ⟨_,hx⟩]⟩
    exact .inr ⟨i,by rwa [old i ⟨_,hx⟩]⟩
  intro i h hn
  by_cases hh : use i
  · have he : dg (parityBad G p) i=2 := hh.1
    have hx : x i=1 := hh.2.1
    have := hc.half i
    omega
  rw [show L i=J i from dite_eq_right hh] at hn
  exact hi _ h hn

#print axioms extend_plan
end
end ClackyTLIR.Split
