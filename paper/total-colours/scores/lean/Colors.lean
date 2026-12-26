import Paint
namespace FixedTotals
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V]
set_option maxHeartbeats 1700000
open SimpleGraph
variable {G : SimpleGraph V} {r b : V → ℕ}

variable [DecidableRel G.Adj]

def Painted (G : SimpleGraph V) [DecidableRel G.Adj] (r b : V → ℕ) :=
  ∃ (a : V → Fin 2) (e : Sym2 V → Fin 2), score G a e 0 = r ∧ score G a e 1 = b ∧
    ∀ u v, G.Adj u v → score G a e (e s(u,v)) u ≠ score G a e (e s(u,v)) v

theorem fixedScore_iff : Painted G r b ↔ Admissible G r b := by
  constructor
  · rintro ⟨a,e,rfl,rfl,h⟩
    have ht : goodTotals G (score G a e 0) (score G a e 1) := by
      rw [score_row,score_row]
      exact totals_board
    apply (red_iff ht).mp
    refine ⟨board G a e 0,board_symm _,(score_row _).symm,?_,?_,?_⟩
    · exact fun _ _ h' => h'.imp And.left And.left
    · intro i j hij he
      have ht' := h i j hij
      rwa [(board_edge hij).mp he] at ht'
    · intro i j hij he
      have t : e s(i,j) ≠ 0 := fun hh => he ((board_edge hij).mpr hh)
      have ht' := h i j hij
      rwa [show e s(i,j) = 1 by omega] at ht'
  · intro h
    obtain ⟨R,hp,hr,hg,h1,h2⟩ := (red_iff h.1).mpr h
    let J : SimpleGraph V := {
      Adj := fun i j => G.Adj i j ∧ R i j
      symm := ⟨fun _ _ t => ⟨t.1.symm,hp t.2⟩⟩
      loopless := ⟨fun _ h' => h'.1.ne rfl⟩ }
    let a := fun i => if R i i then (0:Fin 2) else 1
    let e := fun x => if x ∈ J.edgeSet then (0:Fin 2) else 1
    have he : ∀ i j, e s(i,j) = 0 ↔ G.Adj i j ∧ R i j := by
      intro i j
      simp [e,J]
    have hb : board G a e 0 = R := by
      funext i j
      apply propext
      by_cases h' : i=j
      · subst j
        simp [board,a]
      · constructor
        · rintro (⟨k,_⟩|⟨_,k⟩)
          · exact (h' k).elim
          · exact ((he _ _).mp k).2
        · intro t
          have k := (hg t).resolve_left h'
          exact .inr ⟨k,(he _ _).mpr ⟨k,t⟩⟩
    have hred : score G a e 0 = r := by rw [score_row,hb,hr]
    have hblue : score G a e 1 = b := by
      funext i
      have hl := totals_board (G := G) (a := a) (e := e) i
      rw [hb,hr] at hl
      rw [score_row]
      have ht := h.1 i
      omega
    refine ⟨a,e,hred,hblue,?_⟩
    intro i j hij
    by_cases h' : e s(i,j)=0
    · rw [h',hred]
      exact h1 hij ((he i j).mp h').2
    · rw [show e s(i,j)=1 by omega,hblue]
      exact h2 hij fun k => h' ((he i j).mpr ⟨hij,k⟩)

theorem colors_iff (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∃ r b, Painted G r b) ↔ ∃ r b, Admissible G r b := by
  exact exists_congr fun _ => exists_congr fun _ => fixedScore_iff

#print axioms fixedScore_iff
#print axioms colors_iff
end
end FixedTotals
