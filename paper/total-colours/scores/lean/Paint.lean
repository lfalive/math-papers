import Scores
namespace FixedTotals
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V]
set_option maxHeartbeats 1700000
open SimpleGraph
variable {G : SimpleGraph V} {r b : V → ℕ}

def board (G : SimpleGraph V) (a : V → Fin 2) (e : Sym2 V → Fin 2)
    (k : Fin 2) (i j : V) :=
  (i = j ∧ a i=k) ∨ (G.Adj i j ∧ e s(i,j)=k)

variable {a : V → Fin 2} {e : Sym2 V → Fin 2}

omit [Fintype V] in
lemma board_symm (k : Fin 2) : Paired (board G a e k) := by
  rintro i j (⟨h,t⟩|⟨h,t⟩)
  · subst j
    exact .inl ⟨rfl,t⟩
  · exact .inr ⟨h.symm,by rwa [Sym2.eq_swap]⟩

omit [Fintype V] in
lemma board_edge {k : Fin 2} {i j : V} (h : G.Adj i j) :
    board G a e k i j ↔ e s(i,j) = k :=
  ⟨fun hh => hh.elim (fun t => (h.ne t.1).elim) And.right,fun t => .inr ⟨h,t⟩⟩

def score (G : SimpleGraph V) [DecidableRel G.Adj] (a : V → Fin 2)
    (e : Sym2 V → Fin 2) (k : Fin 2) (v : V) :=
  (univ.filter (fun w => G.Adj v w ∧ e s(v,w) = k)).card + if a v = k then 1 else 0

lemma score_row [DecidableRel G.Adj] (k : Fin 2) : score G a e k = row (board G a e k) := by
  funext i
  let F := fun i j => G.Adj i j ∧ e s(i,j) = k
  let D := fun i j => i=j ∧ a i=k
  have hh : ∀ i j, board G a e k i j ↔ F i j ∨ D i j := fun _ _ => or_comm
  have hd : ∀ i j, F i j → ¬D i j := fun _ _ h t => h.1.ne t.1
  have hf : row F i = (univ.filter (fun w => G.Adj i w ∧ e s(i,w) = k)).card := by
    unfold row
    apply congrArg Finset.card
    ext j
    simp [F]
  rw [row_sum hh hd,hf,score]
  by_cases hi : a i=k
  · simp [row_eq,D,hi,tick]
  · simp [row_eq,D,hi,tick]

lemma totals_board :
    goodTotals G (row (board G a e 0)) (row (board G a e 1)) := by
  let R := fun i j => G.Adj i j ∨ i = j
  let I : Mat V := Eq
  have hd : ∀ i j, board G a e 0 i j → ¬board G a e 1 i j := by
    intro i j h t
    by_cases hi : i=j
    · subst j
      simp [board] at h t
      omega
    · simp [board,hi] at h t
      omega
  have he : ∀ i j, R i j ↔ board G a e 0 i j ∨ board G a e 1 i j := by
    intro i j
    by_cases hi : i=j
    · subst j
      simp [R,board]
      omega
    · by_cases hg : G.Adj i j
      · simp [R,board,hg,hi]
        omega
      · simp [R,board,hg,hi]
  intro i
  have ht : row I i = 1 := by simp [row_eq,tick,I]
  rw [←row_sum he hd,row_sum (F := G.Adj) (D := I) (R := R) (fun _ _ => Iff.rfl)
    (fun _ _ h => h.ne),ht]

#print axioms totals_board
#print axioms score_row
end
end FixedTotals
