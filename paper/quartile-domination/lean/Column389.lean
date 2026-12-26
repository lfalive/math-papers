import Price389
open Finset SimpleGraph
namespace WoW389
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def cols (A : Finset V) (d : ℕ) := Aᶜ.filter fun v => cnt G v A = d
def big (A : Finset V) := Aᶜ.filter fun v => 5 ≤ cnt G v A
def mat (A : Finset V) (v : V) := A.filter (G.Adj v)
def smallCol (A : Finset V) := Aᶜ \ big G A
def spread (A : Finset V) (x : V) :=
  ∏ v ∈ smallCol G A, if x ∈ mat G A v then retain (mat G A v).card else 1
def profit (A : Finset V) (x : V) : ℝ := 60 * ((cnt G x (big G A) - 1 : ℕ):ℝ)
def budgetCol (A : Finset V) := ∑ v ∈ Aᶜ, (tax (cnt G v A) : ℝ)
variable {G} {A : Finset V}

theorem spread_eq (h : ∀ v ∈ Aᶜ, 2 ≤ cnt G v A) {x : V} (hx : x ∈ A) :
    spread G A x = (0:ℝ)^(cnt G x (cols G A 2)) *
      (1/3)^(cnt G x (cols G A 3)) * (1/2)^(cnt G x (cols G A 4)) := by
  let f := fun d v => cnt G v A = d ∧ G.Adj x v
  have hh : ∀ d : ℕ, d ≤ 4 → ∀ w : ℝ,
      (∏ v ∈ smallCol G A, if f d v then w else 1) = w^(cnt G x (cols G A d)) := by
    intro d hd w
    have he : (smallCol G A).filter (f d) = (cols G A d).filter (G.Adj x) := by
      ext v
      simp only [f,smallCol,big,cols,mem_filter,mem_sdiff]
      constructor
      · rintro ⟨⟨hv,_⟩,h₁,h₂⟩
        exact ⟨⟨hv,h₁⟩,h₂⟩
      · rintro ⟨⟨hv,h₁⟩,h₂⟩
        exact ⟨⟨hv,fun e => by have := e.2; omega⟩,h₁,h₂⟩
    rw [← prod_filter,he,prod_const]
    rfl
  rw [← hh 2 (by decide),← hh 3 (by decide),← hh 4 (by decide),
    ← prod_mul_distrib,← prod_mul_distrib]
  apply prod_congr rfl
  intro v hv
  obtain ⟨hv,hh'⟩ := mem_sdiff.mp hv
  have ht := h v hv
  have hu : cnt G v A < 5 := by
    by_contra! hh
    exact hh' (mem_filter.mpr ⟨hv,hh⟩)
  have he : x ∈ mat G A v ↔ G.Adj x v := by simp [mat,hx,adj_comm]
  rw [if_congr he rfl rfl]
  change (if G.Adj x v then retain (cnt G v A) else 1) = _
  have hor : cnt G v A = 2 ∨ cnt G v A = 3 ∨ cnt G v A = 4 := by omega
  by_cases e : G.Adj x v <;> rcases hor with hd|hd|hd <;> norm_num [f,hd,e,retain]

theorem decomp_cnt (h : ∀ v ∈ Aᶜ, 2 ≤ cnt G v A) (x : V) :
    cnt G x Aᶜ = cnt G x (cols G A 2) + cnt G x (cols G A 3) + cnt G x (cols G A 4) +
      cnt G x (big G A) := by
  have eq : ∀ d, cnt G x (cols G A d) =
      ∑ v ∈ Aᶜ, if cnt G v A = d then (if G.Adj x v then 1 else 0 : ℕ) else 0 :=
    fun d => by rw [cnt,card_filter,cols,sum_filter]
  rw [eq,eq,eq]
  unfold cnt big
  rw [card_filter,card_filter,sum_filter,← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro v hv
  have := h v hv
  change (if G.Adj x v then 1 else 0 : ℕ) =
    (((if cnt G v A = 2 then _ else _) + (if cnt G v A = 3 then _ else _)) +
      (if cnt G v A = 4 then _ else _)) + (if 5 ≤ cnt G v A then _ else _)
  split_ifs <;> omega

theorem tax_eq (h : ∀ v ∈ Aᶜ, 2 ≤ cnt G v A) :
    budgetCol G A = 267*(edges G A (cols G A 2):ℝ) +
      117*(edges G A (cols G A 3):ℝ) + 81*(edges G A (cols G A 4):ℝ) +
      120*((big G A).card:ℝ) := by
  rw [edges_symm,edges_symm G A,edges_symm G A]
  simp only [edges,cols,big,card_filter,sum_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero,
    Nat.cast_one,mul_sum,← sum_add_distrib]
  unfold budgetCol
  refine sum_congr rfl fun v hv => ?_
  have := h v hv
  have hor : cnt G v A = 2 ∨ cnt G v A = 3 ∨ cnt G v A = 4 ∨ 5 ≤ cnt G v A := by omega
  rcases hor with he|he|he|he
  · norm_num [tax,he]
  · norm_num [tax,he]
  · norm_num [tax,he]
  · norm_num [tax,he,show cnt G v A ≠ 2 by omega,
      show cnt G v A ≠ 3 by omega,show cnt G v A ≠ 4 by omega]

end
end WoW389
