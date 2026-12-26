import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Multiset.Sort
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- Independently usable sublemmas for Written on the Wall II, 389a.
   All cardinalities and the index in the ceiling variant follow the task statement. -/
open Finset SimpleGraph
namespace WoW389
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def cnt (v : V) (D : Finset V) := (D.filter (G.Adj v)).card
def low := (univ : Finset V).filter fun v => G.degree v ≤ 2
def freq (d : ℕ) := ((univ : Finset V).filter fun v => G.degree v = d).card
def mult := (univ : Finset V).sup fun v => freq G (G.degree v)
def degrees := ((univ : Finset V).val.map fun v => G.degree v).sort (· ≤ ·)
def quart := (degrees G).getD ((Fintype.card V + 3) / 4 - 1) 0
def dominates (D : Finset V) := ∀ v, v ∉ D → 2 ≤ cnt G v D
noncomputable def gamma := sInf {k : ℕ | ∃ D : Finset V, D.card = k ∧ dominates G D}

omit [Fintype V] [DecidableEq V] in
theorem bound {D : Finset V} (h : dominates G D) : gamma G ≤ D.card :=
  Nat.sInf_le (show D.card ∈ {k : ℕ | ∃ E : Finset V, E.card = k ∧ dominates G E}
    from ⟨D,rfl,h⟩)

def edges (A B : Finset V) := ∑ v ∈ A, cnt G v B
def cut (A : Finset V) := edges G A Aᶜ
def maximal (A : Finset V) := ∀ B, cut G B ≤ cut G A

omit [Fintype V] [DecidableEq V] in
theorem edges_symm (A B : Finset V) : edges G A B = edges G B A := by
  simp only [edges, cnt, card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun b _ => sum_congr rfl fun a _ => ?_
  simp only [G.adj_comm (v := a)]

theorem cut_compl (A : Finset V) : cut G Aᶜ = cut G A := by
  unfold cut
  rw [compl_compl,edges_symm]

theorem max_compl {A : Finset V} (h : maximal G A) : maximal G Aᶜ :=
  fun B => by rw [cut_compl]; exact h B

theorem max_exists : ∃ A, maximal G A := by
  obtain ⟨A,_,h⟩ := exists_max_image univ (cut G) univ_nonempty
  exact ⟨A,fun B => h B (mem_univ B)⟩

theorem cnt_sum (v : V) (A : Finset V) :
    cnt G v A + cnt G v Aᶜ = G.degree v := by
  have h : A ∪ Aᶜ = univ := by ext; simp
  have h' : Disjoint (A.filter (G.Adj v)) (Aᶜ.filter (G.Adj v)) :=
    disjoint_left.mpr fun w hw hw' =>
      (mem_compl.mp (mem_filter.mp hw').1) (mem_filter.mp hw).1
  unfold cnt
  rw [← card_union_of_disjoint h', ← filter_union, h, ← G.neighborFinset_eq_filter,
    G.card_neighborFinset_eq_degree]

omit [Fintype V] [DecidableEq V] in
theorem cnt_mono (v : V) {A B : Finset V} (h : A ⊆ B) :
    cnt G v A ≤ cnt G v B :=
  card_le_card (filter_subset_filter _ h)

omit [Fintype V] in
theorem edge_ins {v : V} {A : Finset V} (hv : v ∉ A) (B : Finset V) :
    edges G (insert v A) B = cnt G v B + edges G A B :=
  sum_insert hv

theorem flip {A : Finset V} {v : V} (hv : v ∉ A) :
    cut G (insert v A) + cnt G v A = cut G A + cnt G v Aᶜ := by
  have ha : v ∈ Aᶜ := mem_compl.mpr hv
  have he : edges G Aᶜ A = cnt G v A + edges G (Aᶜ.erase v) A := by
    simpa only [insert_erase ha] using edge_ins G (notMem_erase v Aᶜ) A
  have hc : cnt G v (Aᶜ.erase v) = cnt G v Aᶜ := by
    have eq : (Aᶜ.erase v).filter (G.Adj v) = Aᶜ.filter (G.Adj v) := by
      ext w
      by_cases h : w = v
      · subst w; simp
      · simp [h]
    exact congrArg card eq
  unfold cut
  rw [compl_insert, edge_ins G hv, hc, edges_symm G A (Aᶜ.erase v), edges_symm G A Aᶜ, he]
  omega

theorem across {A : Finset V} (h : maximal G A) {v : V} (hv : v ∉ A) :
    G.degree v ≤ 2 * cnt G v A := by
  have := h (insert v A)
  have := flip G hv
  have := cnt_sum G v A
  omega

theorem max_dominates {A : Finset V} (h : maximal G A) :
    dominates G (A ∪ low G) := by
  intro v hv
  obtain ⟨h₁,h₂⟩ : v ∉ A ∧ v ∉ low G := by simpa using hv
  have hd : 2 < G.degree v := by simpa [low] using h₂
  have ha := across G h h₁
  have hm := cnt_mono G v (subset_union_left (s₁ := A) (s₂ := low G))
  omega

theorem twice_gamma : 2 * gamma G ≤ Fintype.card V + (low G).card := by
  obtain ⟨A,hA⟩ := max_exists G
  have h₁ := bound G (max_dominates G hA)
  have h₂ := bound G (max_dominates G (max_compl G hA))
  have e : Aᶜ ∩ low G = (low G) \ A := by ext; simp [and_comm]
  have u := card_union_add_card_inter Aᶜ (low G)
  rw [e] at u
  have v := card_union_add_card_inter A (low G)
  have w := card_sdiff_add_card_inter (low G) A
  rw [inter_comm] at w
  have t := card_compl_add_card A
  omega

end WoW389
#print axioms WoW389.twice_gamma
