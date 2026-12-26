import Mate389
import Joint389

/-! Orientation averages of free bits. -/
open Finset SimpleGraph
namespace WoW389.Anchor.Mates
noncomputable section
open Lottery WoW389.Tree
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
variable (M : Mates G)

def clean (A : Finset V) := ∀ x ∈ A, M.p x ∉ A
def remote (A B : Finset V) := ∀ x ∈ A, x ∉ B ∧ M.p x ∉ B

omit [Fintype V] [DecidableEq V] in
theorem remote_symm {A B : Finset V} (h : M.remote A B) : M.remote B A := by
  intro y hy
  exact ⟨fun h' => (h y h').1 hy,fun h' => (h _ h').2 (by rwa [M.back])⟩

omit [Fintype V] in
theorem remote_hits {A B : Finset V} (h : M.remote A B) (x : V) (hx : x ∈ A)
    (X : Finset V) : Lottery.hits B (M.swap x X) = Lottery.hits B X :=
  M.fixed_hits (h x hx).1 (h x hx).2 X

theorem av_bit (x : V) (f : ℕ → Finset V → ℝ)
    (hf : ∀ i X, f i (M.swap x X) = f i X) :
    M.draw.av (fun X => f (mark X x) X) =
      M.draw.av (fun X => (1/2)*(f 0 X + f 1 X)) := by
  conv_lhs => rw [M.average x]
  apply M.draw.eq
  intro X hX
  rw [hf,M.flip_bit x (M.mem_pop.mp hX)]
  by_cases hx : x ∈ X <;> simp [mark,hx,add_comm]

theorem av_hits (A : Finset V) (h : M.clean A) (f : ℕ → Finset V → ℝ)
    (hf : ∀ i x, x ∈ A → ∀ X, f i (M.swap x X) = f i X) :
    M.draw.av (fun X => f (Lottery.hits A X) X) =
      half A.card (fun j => M.draw.av (fun X => f j X)) := by
  induction A using Finset.induction_on generalizing f with
  | empty => simp [half,Lottery.hits,bin_zero]
  | @insert x A hx ih =>
    have he : M.p x ∉ A := fun h' => h x (mem_insert_self _ _) (mem_insert_of_mem h')
    have hA : M.clean A := fun y hy hy' => h y (mem_insert_of_mem hy) (mem_insert_of_mem hy')
    have hs (X : Finset V) : Lottery.hits (insert x A) X = Lottery.hits A X+mark X x := by
      by_cases hX : x ∈ X <;> simp [Lottery.hits,insert_inter_of_mem,insert_inter_of_notMem,mark,hX,hx]
    simp_rw [hs]
    rw [M.av_bit x (fun i X => f (Lottery.hits A X+i) X)
       (fun i X => by rw [M.fixed_hits hx he,hf _ _ (mem_insert_self _ _)]),
       M.draw.scale,M.draw.add]
    simp only [add_zero]
    rw [ih hA f (fun i y hy => hf i y (mem_insert_of_mem hy)),
      ih hA (fun j X => f (j+1) X) (fun i y hy => hf _ y (mem_insert_of_mem hy)),
      card_insert_of_notMem hx]
    unfold half
    rw [bin_succ]
    unfold shift
    ring

#print axioms av_hits
end
end WoW389.Anchor.Mates
