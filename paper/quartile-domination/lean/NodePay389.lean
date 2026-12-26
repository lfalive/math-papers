import Long389
import FlipEdge389

/-! Expected local prices for a matching orientation. -/
open Finset SimpleGraph
namespace WoW389.Anchor.Mates
noncomputable section
open Lottery WoW389.Tree
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable (M : Mates G) (x y : V)

def ticket (X : Finset V) : ℝ :=
  meter (G.degree x) (M.q x) (mark X x) (nonmate G X x)

theorem expected (hd : 3 ≤ G.degree x) :
    M.draw.av (M.ticket x) ≤ goalD (G.degree x) := by
  let d := G.degree x
  let q := M.q x
  let A := M.singles x
  let f := fun i X => (meter d q i (q+Lottery.hits A X):ℝ)
  have he : M.draw.av (M.ticket x) = M.draw.av (fun X => f (mark X x) X) := by
    apply M.draw.eq
    intro X hX
    rw [ticket,M.observed x (M.mem_pop.mp hX)]
  have hs (i : ℕ) (X : Finset V) : f i (M.swap x X) = f i X := by
    unfold f
    rw [M.fixed_hits (M.single_out x).1 (M.single_out x).2]
  rw [he,M.av_bit x f hs,M.draw.scale]
  have hf (X : Finset V) : f 0 X + f 1 X = (charge d q (q+Lottery.hits A X):ℝ) :=
    (Nat.cast_add _ _).symm
  simp_rw [hf]
  rw [M.av_hits A (M.single_clean x) (fun j _ => (charge d q (q+j):ℝ)) (by intros; rfl)]
  simp_rw [M.draw.const]
  have hq : 2*q ≤ d-1 := (M.ok_kind x (M.p x) (M.adj x)).1
  have hA : A.card = loose d q := M.single_card x
  rw [hA]
  linarith only [charge_bound hd hq]

def minorPay := allowance (G.degree x) (M.q x) (M.kind x y)
def extraPay (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) (x y : V) :=
  mark X y * top (mark X x) (nonmate G X x) +
    mark X x * incoming (nonmate G X x)
def portion (X : Finset V) : ℝ :=
  if G.degree x ≤ 11 then (M.minorPay x y:ℝ) else extraPay G X x y

theorem small_amount :
    ∑ y ∈ G.neighborFinset x, M.minorPay x y = totalAllow (G.degree x) (M.q x) := by
  have hp : M.p x ∉ M.others x := notMem_erase _ _
  have he : G.neighborFinset x = insert (M.p x) (M.others x) := (insert_erase (M.n_member x)).symm
  have hh : M.others x = M.singles x ∪ M.full x := by
    ext y
    simp only [full,opposite,singles,mem_union,mem_filter]
    tauto
  have hd : Disjoint (M.singles x) (M.full x) :=
    disjoint_left.mpr fun _ h1 h2 => (mem_filter.mp h1).2 (mem_filter.mp h2).2
  have h1 : ∀ y ∈ M.singles x, M.minorPay x y = allowance (G.degree x) (M.q x) 1 :=
    fun y h => by rw [minorPay,(M.kind_one x y).mpr h]
  have h2 : ∀ y ∈ M.full x, M.minorPay x y = allowance (G.degree x) (M.q x) 2 := by
    intro y h
    have hm : y ≠ M.p x := (mem_erase.mp (mem_filter.mp h).1).1
    simp [minorPay,kind,hm,disjoint_right.mp hd h]
  rw [he,sum_insert hp,hh,sum_union hd,sum_congr rfl h1,sum_congr rfl h2]
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id,M.single_card,M.full_eq,totalAllow,minorPay,
    (M.kind_zero x _).mpr rfl,add_assoc]

theorem high_amount {X : Finset V} (h : M.trial X) :
    ∑ y ∈ G.neighborFinset x, extraPay G X x y =
      (nonmate G X x + 1 - mark X x) * top (mark X x) (nonmate G X x) +
      mark X x * G.degree x * incoming (nonmate G X x) := by
  have he : ∑ y ∈ G.neighborFinset x, mark X y = cnt G x X := by
    rw [hits_count]
    simp [mark,Lottery.hits]
  have hc : cnt G x X = nonmate G X x + 1 - mark X x := by
    by_cases hx : x ∈ X
    · simp [nonmate,mark,hx]
    have hp : 0 < cnt G x X :=
      card_pos.mpr ⟨M.p x,mem_filter.mpr ⟨(h _).mpr hx,M.adj x⟩⟩
    unfold nonmate
    omega
  simp only [extraPay,sum_add_distrib,← sum_mul,he,sum_const,nsmul_eq_mul,Nat.cast_id,
    card_neighborFinset_eq_degree]
  conv_lhs => enter [1,1]; rw [hc]
  ring

theorem ticket_eq {X : Finset V} (h : M.trial X) :
    M.ticket x X = expense (mark X x) (nonmate G X x) +
      ∑ y ∈ G.neighborFinset x, M.portion x y X := by
  rw [ticket,meter,Nat.cast_add]
  by_cases hx : G.degree x ≤ 11
  · simp only [portion,hx,↓reduceIte,← Nat.cast_sum,M.small_amount]
  · simp only [portion,hx,↓reduceIte,← Nat.cast_sum,M.high_amount x h]

#print axioms expected
#print axioms ticket_eq
end
end WoW389.Anchor.Mates
