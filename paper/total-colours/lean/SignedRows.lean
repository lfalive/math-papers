import Mathlib.Combinatorics.SimpleGraph.Hall
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Tauto
namespace SignedRows
open Finset
noncomputable section
variable {I E : Type*} [Fintype E]

def val (a : I → E → ℤ) (x : E → Bool) (i : I) : ℤ :=
  ∑ e, if x e then a i e else 0

def delta (a : I → E → ℤ) (x : E → Bool) (i : I) (e : E) : ℤ :=
  if x e then -a i e else a i e

def flip [DecidableEq E] (x : E → Bool) (e : E) : E → Bool :=
  Function.update x e (!x e)

theorem flip_val [DecidableEq E] (a : I → E → ℤ) (x : E → Bool) (i : I) (e : E) :
    val a (flip x e) i = val a x i + delta a x i e := by
  unfold val
  rw [←add_sum_erase _ _ (mem_univ e),←add_sum_erase _ (fun d => if x d then a i d else 0) (mem_univ e)]
  have heq : (∑ d ∈ univ.erase e, if flip x e d then a i d else 0) =
      ∑ d ∈ univ.erase e, if x d then a i d else 0 := by
    apply sum_congr rfl
    intro d hd
    rw [show flip x e d = x d from Function.update_of_ne (mem_erase.mp hd).1 _ _]
  rw [heq]
  cases h : x e <;> simp [delta,flip,h] <;> ring

theorem flip_out [DecidableEq E] {a : I → E → ℤ} {i : I} {e : E} (x : E → Bool)
    (hz : a i e = 0) : val a (flip x e) i = val a x i := by
  rw [flip_val];simp [delta,hz]

theorem flip_in [DecidableEq E] {a : I → E → ℤ} {i : I} {e : E} (x : E → Bool)
    (hn : a i e ≠ 0) : val a (flip x e) i ≠ val a x i := by
  rw [flip_val]
  cases h : x e <;> simp [delta,h,hn]

def linked (a : I → E → ℤ) (i j : I) := ∃ e, a i e ≠ 0 ∧ a j e ≠ 0

def connected (a : I → E → ℤ) (t : Finset I) : Prop :=
  ∀ P : I → Prop, (∃ i ∈ t, P i) →
    (∀ i ∈ t, ∀ j ∈ t, P i → linked a i j → P j) → ∀ j ∈ t, P j

omit [Fintype E] in
theorem connected_insert [DecidableEq I] {a : I → E → ℤ} {t : Finset I}
    (hc : connected a t) {i j : I} (hi : i ∈ t) (hl : linked a i j) :
    connected a (insert j t) := by
  intro P hp hs
  have hi' : i ∈ insert j t := mem_insert_of_mem hi
  have hj : j ∈ insert j t := mem_insert_self j _
  have hex : ∃ u ∈ t, P u := by
    obtain ⟨u,hu,pu⟩ := hp
    rcases mem_insert.mp hu with rfl|hu
    · obtain ⟨e,he,he'⟩ := hl
      exact ⟨i,hi,hs _ hj i hi' pu ⟨e,he',he⟩⟩
    · exact ⟨u,hu,pu⟩
  have h := hc P hex (fun x hx y hy => hs x (mem_insert_of_mem hx) y (mem_insert_of_mem hy))
  intro v hv
  rcases mem_insert.mp hv with rfl|hv
  · exact hs i hi' _ hj (h i hi) hl
  · exact h v hv

def sparse (a : I → E → ℤ) (s : Finset I) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, ∀ k ∈ s, ∀ e, a i e ≠ 0 → a j e ≠ 0 → a k e ≠ 0 →
    i = j ∨ i = k ∨ j = k

def solves (a : I → E → ℤ) (b : I → ℤ) (s : Finset I) : Prop :=
  ∃ x : E → Bool, ∀ i ∈ s, val a x i ≠ b i

theorem solves_union {a : I → E → ℤ} {b : I → ℤ} {t u : Finset I} [DecidableEq I]
    (ht : solves a b t) (hu : solves a b u)
    (hsep : ∀ i ∈ t, ∀ j ∈ u, ¬ linked a i j) : solves a b (t ∪ u) := by
  classical
  obtain ⟨x,hx⟩ := ht
  obtain ⟨y,hy⟩ := hu
  let z (e : E) := if ∃ i ∈ t, a i e ≠ 0 then x e else y e
  refine ⟨z,?_⟩
  intro i hi
  rcases mem_union.mp hi with h|h
  · have hv : val a z i = val a x i := by
      apply sum_congr rfl
      intro e _
      by_cases h0 : a i e = 0
      · simp [h0]
      simp only [z,ite_eq_left (show ∃ j ∈ t, a j e ≠ 0 from ⟨i,h,h0⟩)]
    rw [hv]; exact hx i h
  · have hv : val a z i = val a y i := by
      apply sum_congr rfl
      intro e _
      by_cases h0 : a i e = 0
      · simp [h0]
      have hw : ¬∃ j ∈ t, a j e ≠ 0 := by
        rintro ⟨j,hj,hr⟩
        exact hsep j hj i h ⟨e,hr,h0⟩
      simp [z,hw]
    rw [hv]; exact hy i h
#print axioms flip_val
#print axioms connected_insert
#print axioms solves_union
end
end SignedRows
