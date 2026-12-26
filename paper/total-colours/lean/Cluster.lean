import Claims
namespace ClackyTLIR.Split
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V]
set_option maxHeartbeats 2500000


lemma sole {K : SimpleGraph V} {x y z : V} (h : dg K x ≤ 1)
    (hy : (K).Adj x y) (hz : (K).Adj x z) : y=z := by
  rw [dg_eq,←card_neighborFinset_eq_degree] at h
  exact card_le_one.mp h y ((K.mem_neighborFinset _ _).mpr hy) z ((K.mem_neighborFinset _ _).mpr hz)


def region (H : SimpleGraph V) (u v : V) :=
  H.neighborFinset u ∪ H.neighborFinset v

def SparseFans (H : SimpleGraph V) :=
  ∀ (s : Finset V) (u v : V → V), (∀ i ∈ s, TwinFans H (u i) (v i) i) →
    (s : Set V).PairwiseDisjoint (fun i => region H (u i) (v i)) → s.card ≤ 3

def ColourBlocks (H : SimpleGraph V) (c : V → V) :=
  ∀ u v, H.Adj u v → 3 ≤ dg H u → 3 ≤ dg H v → c u=c v

def ByBlock (H : SimpleGraph V) (c : V → V) :=
  ∀ (s : Finset V) (u v : V → V), (∀ i ∈ s, TwinFans H (u i) (v i) i) →
    (s : Set V).PairwiseDisjoint (fun i => region H (u i) (v i)) →
    ∀ r, (∀ i ∈ s, c i=r) → s.card ≤ 3

def heavy (K O : SimpleGraph V) (p : V → ℕ) :=
  univ.filter fun w => 1 ≤ dg K w ∧ ∃ u v, scant K O p u w ∧ scant K O p v w ∧ u ≠ v

variable {G : SimpleGraph V} {p : V → ℕ}
local notation "K" => parityBad G p
local notation "O" => parityOptionalHost G p
local notation "H" => paritySameGraph G

def localRole (G : SimpleGraph V) (p : V → ℕ) (i x : V) : Prop :=
  (x=i ∧ p x=0 ∧ free (parityBad G p) (parityOptionalHost G p) x) ∨
  scant (parityBad G p) (parityOptionalHost G p) p x i ∨
  (p x=0 ∧ ¬ free (parityBad G p) (parityOptionalHost G p) x ∧
    ∃ a b, scant (parityBad G p) (parityOptionalHost G p) p a i ∧
      scant (parityBad G p) (parityOptionalHost G p) p b i ∧
      (parityBad G p).Adj a b ∧ (parityOptionalHost G p).Adj a x)

lemma opt_unique {a i x : V} (h : scant K O p a i) (ha : (O).Adj a x)
    (hf : free K O x) : i=x :=
  card_le_one.mp h.2.2.1.le _ (mem_filter.mpr ⟨((O).mem_neighborFinset _ _).mpr h.2.2.2.1,h.2.2.2.2⟩)
    _ (mem_filter.mpr ⟨((O).mem_neighborFinset _ _).mpr ha,hf⟩)

lemma local_role (hc : GoodCut G p) {a b i x : V} (ha : scant K O p a i)
    (hb : scant K O p b i) (he : (K).Adj a b) (hx : (H).Adj a x) : localRole G p i x := by
  by_cases hp : p a=p x
  · have h : (K).Adj a x := ⟨hx.1,hp,hx.2⟩
    exact .inr (.inl ((sole (hc.small a ha.1) he h) ▸ hb))
  have ho : (O).Adj a x := ⟨hx.1,hp,hx.2⟩
  have hz : p x=0 := by have := ha.1;have := hc.bits x;omega
  by_cases hf : free K O x
  · exact .inl ⟨(opt_unique ha ho hf).symm,hz,hf⟩
  exact .inr (.inr ⟨hz,hf,a,b,ha,hb,he,ho⟩)

theorem unique_role (hc : GoodCut G p) {i j x : V} (hi : localRole G p i x)
    (hj : localRole G p j x) : i=j := by
  rcases hi with ⟨rfl,hp,hf⟩|hs|⟨hp,hf,a,b,ha,hb,he,ho⟩ <;>
    rcases hj with ⟨rfl,hp',hf'⟩|hs'|⟨hp',hf',c,d,hc',_,_,ho'⟩
  · rfl
  · have := hs'.1;omega
  · contradiction
  · have := hs.1;omega
  · exact opt_unique hs hs'.2.2.2.1 hs'.2.2.2.2
  · have := hs.1;omega
  · contradiction
  · have := hs'.1;omega
  by_cases hne : a=c
  · subst c;exact opt_unique ha hc'.2.2.2.1 hc'.2.2.2.2
  have hm : 2 ≤ dg K x := by
    by_contra! hn
    have ht : dg O x ≤ 1 := by unfold free at hf;omega
    have h := sole ht ho.symm ho'.symm
    exact hne h
  rcases hc.shared _ _ _ ha.1 hc'.1 ha.2.1 hc'.2.1 ho ho' hm with rfl|had
  · exact opt_unique ha hc'.2.2.2.1 hc'.2.2.2.2
  have hh := sole (hc.small _ ha.1) he had
  subst c
  exact opt_unique hb hc'.2.2.2.1 hc'.2.2.2.2


theorem heavy_bound (hc : GoodCut G p) {c : V → V} (ht : ByBlock H c) (r : V) :
    ((heavy K O p).filter fun i => c i=r).card ≤ 3 := by
  classical
  let s := (heavy K O p).filter fun i => c i=r
  have hx (i : V) : ∃ a b, i ∈ s → scant K O p a i ∧ scant K O p b i ∧ (K).Adj a b ∧
      TwinFans H a b i := by
    by_cases hi : i ∈ s
    · obtain ⟨hm,a,b,ha,hb,hn⟩ := (mem_filter.mp (mem_filter.mp hi).1).2
      exact ⟨a,b,fun _ => ⟨ha,hb,((hc.rare a i ha hm).2 b hb).resolve_left hn⟩⟩
    exact ⟨i,i,fun h => (hi h).elim⟩
  choose a b hp using hx
  have role (i x) (hi : i ∈ s) (hx : x ∈ region H (a i) (b i)) : localRole G p i x := by
    obtain ⟨ha,hb,he,_⟩ := hp i hi
    rcases mem_union.mp hx with h|h
    · exact local_role hc ha hb he (((H).mem_neighborFinset _ _).mp h)
    exact local_role hc hb ha he.symm (((H).mem_neighborFinset _ _).mp h)
  refine ht s a b (fun i hi => (hp i hi).2.2.2) ?_ r (fun i hi => (mem_filter.mp hi).2)
  intro i hi j hj hn
  exact disjoint_left.mpr fun x h h' => hn (unique_role hc (role i x hi h) (role j x hj h'))

#print axioms unique_role
#print axioms heavy_bound
end
end ClackyTLIR.Split
