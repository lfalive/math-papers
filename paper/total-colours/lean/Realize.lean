import Slack
namespace ClackyTLIR.Split
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V]
set_option maxHeartbeats 2500000

variable {G : SimpleGraph V} {p : V → ℕ} {J : V → Finset V}

def fan (J : V → Finset V) (h : ∀ v, v ∉ J v) : SimpleGraph V where
  Adj v w := w ∈ J v ∨ v ∈ J w
  symm := ⟨fun _ _ hh => hh.symm⟩
  loopless := ⟨fun v hh => h v (hh.elim id id)⟩

lemma build_fan (O : SimpleGraph V) (L : V → Finset V) (P : V → ℕ)
    (h : ∀ v w, w ∈ L v → P v = 0 ∧ P w = 1 ∧ O.Adj v w) :
    ∃ X : SimpleGraph V, X ≤ O ∧ (∀ v w, X.Adj v w ↔ w ∈ L v ∨ v ∈ L w) ∧
      ∀ v, P v = 0 → dg X v = (L v).card := by
  classical
  let X := fan L (fun v hv => (h v v hv).2.2.ne rfl)
  refine ⟨X,?_,fun _ _ => Iff.rfl,?_⟩
  · intro v w he
    rcases he with he|he
    · exact (h _ _ he).2.2
    exact (h _ _ he).2.2.symm
  intro v hv
  have he : X.neighborFinset v = L v := by
    ext w
    rw [mem_neighborFinset]
    refine ⟨fun hh => ?_,fun hh => Or.inl hh⟩
    rcases hh with hh|hh
    · exact hh
    have := (h w v hh).2.1;omega
  rw [dg_eq,←card_neighborFinset_eq_degree,he]

def restrictOne (W : SimpleGraph V) (p : V → ℕ) (go : V → Prop) : SimpleGraph V where
  Adj v w := W.Adj v w ∧ (p v = 1 → go v) ∧ (p w = 1 → go w)
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
  loopless := ⟨fun v h => W.loopless.irrefl v h.1⟩

lemma restrict_count {W : SimpleGraph V} (hw : W ≤ parityOptionalHost G p)
    (go : V → Prop) (v : V) (hv : p v = 1) :
    dg (restrictOne W p go) v = if go v then dg W v else 0 := by
  classical
  by_cases hg : go v
  · have he : (restrictOne W p go).neighborFinset v = W.neighborFinset v := by
      ext w
      rw [mem_neighborFinset,mem_neighborFinset]
      exact ⟨fun h => h.1,fun h => ⟨h,fun _ => hg,fun e =>
        ((hw h).2.1 (hv.trans e.symm)).elim⟩⟩
    rw [ite_eq_left hg,dg_eq,dg_eq W,←card_neighborFinset_eq_degree,←card_neighborFinset_eq_degree,he]
  have he : (restrictOne W p go).neighborFinset v = ∅ := by
    ext w
    simp only [mem_neighborFinset,notMem_empty,iff_false]
    exact fun h => hg (h.2.1 hv)
  rw [ite_eq_right hg,dg_eq,←card_neighborFinset_eq_degree,he,card_empty]

theorem realize (hc : GoodCut G p) (hj : Plan G p J)
    (l : V → ℕ) (hl : ∀ v, l v + (J v).card ≤ dg (parityOptionalHost G p) v) :
    ∃ Y : SimpleGraph V, Y ≤ parityOptionalHost G p ∧
      (∀ v, p v=0 → l v ≤ dg Y v ∧ dg Y v ≤ l v+(J v).card) ∧
      ∀ v w, (parityBad G p).Adj v w → p v=1 →
        RawPairSafe (dg G v) (dg G w)
          (dg (parityBlueBase G p) v+dg Y v) (dg (parityBlueBase G p) w+dg Y w) := by
  classical
  let K := parityBad G p
  let O := parityOptionalHost G p
  let B := parityBlueBase G p
  have zero (v w) (h : O.Adj v w) (hv : p v=0) : p w=1 := by
    have hn := h.2.1
    have := hc.bits w
    omega
  have hJ (v w) (h : w ∈ J v) : p v=0 ∧ p w=1 ∧ O.Adj v w := by
    obtain ⟨hv,ha⟩ := hj.valid v w h
    exact ⟨hv,zero v w ha hv,ha⟩
  obtain ⟨W,hW,ew,dw⟩ := build_fan O J p hJ
  have take (v : V) : ∃ S : Finset V, (p v=0 → S.card = l v) ∧
      ∀ w ∈ S, p v=0 ∧ p w=1 ∧ O.Adj v w ∧ ¬W.Adj v w := by
    by_cases hv : p v=0
    · have n : l v ≤ ((O \ W).neighborFinset v).card := by
        rw [card_neighborFinset_eq_degree,←dg_eq,dg_sdiff O W hW,dw v hv]
        have h : l v+(J v).card ≤ dg O v := hl v
        omega
      obtain ⟨S,hS,hs⟩ := exists_subset_card_eq n
      refine ⟨S,fun _ => hs,?_⟩
      intro w hw
      have hh := ((O \ W).mem_neighborFinset _ _).mp (hS hw)
      exact ⟨hv,zero v w hh.1 hv,hh⟩
    exact ⟨∅,fun he => (hv he).elim,by simp⟩
  choose L len hn using take
  obtain ⟨U,hU,eu,du⟩ := build_fan O L p (fun v w h => by
    obtain ⟨h1,h2,h3,_⟩ := hn v w h;exact ⟨h1,h2,h3⟩)
  have step (v w : V) (h : K.Adj v w) (hv : p v=1) (_ : p w=1) :
      dg K v ≤ 1 ∧ (0 < dg W v ∨ 0 < dg W w) := by
    refine ⟨hc.small v hv,?_⟩
    rcases hj.cover v w h hv with ⟨i,hi⟩|⟨i,hi⟩
    · exact .inl (dg_pos_of_adj ((ew _ _).mpr (Or.inr hi)))
    exact .inr (dg_pos_of_adj ((ew _ _).mpr (Or.inr hi)))
  obtain ⟨go,hgo⟩ := offset_matching K (fun v => p v=1) (fun v => dg B v+dg U v) (dg G) (dg W) step
  let Z := restrictOne W p go
  have hz : Z ≤ W := fun _ _ h => h.1
  have hd (v w : V) (h : U.Adj v w) (h' : Z.Adj v w) : False := by
    rcases (eu v w).mp h with hh|hh
    · exact (hn _ _ hh).2.2.2 (hz h')
    exact (hn _ _ hh).2.2.2 (hz h'.symm)
  refine ⟨U ⊔ Z,sup_le hU (hz.trans hW),?_,?_⟩
  · intro v hv
    rw [dg_union_add hd,du v hv,len v hv]
    have h := DengQiu.dg_mono hz v
    rw [dw v hv] at h
    omega
  intro v w he hv
  have hw := he.2.1.symm.trans hv
  have eq (i) (hi : p i=1) : dg Z i = if go i then dg W i else 0 :=
    restrict_count hW go i hi
  rw [dg_union_add hd,dg_union_add hd,eq _ hv,eq _ hw,←add_assoc,←add_assoc]
  exact hgo v w he hv hw

#print axioms restrict_count
#print axioms realize
end
end ClackyTLIR.Split
