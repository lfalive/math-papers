import Roll389

/-! Translating the finite row comparisons to the total cost of repairs. -/
open Finset SimpleGraph
namespace WoW389.Probe
open Pri.Arith Shape WoW389.Probe.Batch

section Lists
variable {α β : Type} (f g : α → ℕ) (c : ℕ) (X : List α)

theorem lsum_le (h : ∀ x ∈ X, f x ≤ g x) : lsum f X ≤ lsum g X := by
  induction X with
  | nil => exact le_rfl
  | cons x xs ih =>
    simp only [lsum]
    exact Nat.add_le_add (h x List.mem_cons_self) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem lsum_add : lsum (fun x => f x + g x) X = lsum f X + lsum g X := by
  induction X with
  | nil => rfl
  | cons x xs ih => rw [lsum,lsum,lsum,ih]; omega

theorem lsum_mul : lsum (fun x => f x * c) X = lsum f X * c := by
  induction X with
  | nil => simp [lsum]
  | cons x xs ih => rw [lsum,lsum,ih,add_mul]

theorem lsum_sum (b : Finset β) (h : α → β → ℕ) :
    lsum (fun x => ∑ y ∈ b, h x y) X = ∑ y ∈ b, lsum (fun x => h x y) X := by
  induction X with
  | nil => simp [lsum]
  | cons x xs ih => simp only [lsum,ih,sum_add_distrib]
end Lists

namespace Shape
theorem walk_ok (lim : Vec) (f : Vec → Bool) (k : ℕ) (v : Vec)
    (hv : ∀ j, 0 < j → j ≤ k → v j ≤ lim j)
    (h : walk lim f k = true) :
    ∃ t, (∀ j, 0 < j → j ≤ k → t j = v j) ∧ f t = true := by
  induction k generalizing f with
  | zero => exact ⟨_,fun j hj hk => by omega,h⟩
  | succ k ih =>
    rw [walk] at h
    obtain ⟨t,ht,h1⟩ := ih _ (fun _ h2 h3 => hv _ h2 (by omega)) h
    refine ⟨_,?_,all_ok h1 (v (k+1)) (Nat.lt_succ_of_le (hv _ (by omega) le_rfl))⟩
    intro j hj hk
    split
    next hj => rw [hj]
    next hj => exact ht j (by omega) (by omega)

variable {s : Shape} (p : Plan) (i : ℕ)
theorem same_cells {u v : Vec} (k : ℕ) (h : ∀ j, 0 < j → j ≤ k → u j = v j) :
    s.cells p i u k = s.cells p i v k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [cells,cells,ih (fun _ h1 h2 => h _ h1 (by omega)),h _ (by omega) le_rfl]

theorem same_row (c : Book) {u v : Vec}
    (h : ∀ j, 0 < j → j ≤ s.width-1 → u j = v j) (k : ℕ) :
    s.row c i u k = s.row c i v k := by
  have hh : s.offset i u = s.offset i v := by
    rw [offset,offset,acc_eq,acc_eq]
    exact congrArg _ (sum_congr rfl fun j hj => h _ (by omega) (mem_range.mp hj))
  have ht : s.line i u k = s.line i v k := by
    funext p
    rw [line,line,tailCell,tailCell,same_cells p i _ h]
  rw [row,row,hh,tally,tally,ht]

theorem record {c : Book} (ha : s.check c = true) (hi : i < s.width) (hn : 0 < s.size i)
    (v : Vec) (hv : ∀ j, j < s.width → v j ≤ s.limit i j) :
    let d := s.offset i v + v 0
    let e := s.tally c i v (v 0)
    e.1+e.2 ≤ c.rate d + c.fee i ∧ e.1 ≤ c.rate (d+1) + c.fee i := by
  rw [check,Bool.and_eq_true] at ha
  have ht := all_ok ha.2 i hi
  rw [groupTest,ite_eq_right hn.ne'] at ht
  obtain ⟨t,h1,h2⟩ := walk_ok _ _ _ v
    (fun j hj hk => hv j (by omega)) ht
  have hh := all_ok h2 (v 0) (Nat.lt_succ_of_le (hv 0 s.width_pos))
  rw [same_row i c h1] at hh
  exact of_decide_eq_true hh

theorem tally_fst (c : Book) (v : Vec) (u : ℕ) :
    (s.tally c i v u).1 = lsum (fun p => (s.line i v u p).1) c.plans := by
  unfold tally
  induction c.plans with
  | nil => rfl
  | cons p ps ih => exact congrArg ((s.line i v u p).1 + ·) ih

theorem tally_snd (c : Book) (v : Vec) (u : ℕ) :
    (s.tally c i v u).2 = lsum (fun p => (s.line i v u p).2) c.plans := by
  unfold tally
  induction c.plans with
  | nil => rfl
  | cons p ps ih => exact congrArg ((s.line i v u p).2 + ·) ih

variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def fixCount (v : V) (W : Batch V) (t : ℕ) :=
  (W.slots.filter fun j => v ∉ W.pull j ∧ t + cnt G v (W.pull j) < 2).card

theorem fix_none (v : V) (W : Batch V) {t : ℕ} (ht : 2 ≤ t) :
    fixCount G v W t = 0 := by
  exact card_eq_zero.mpr (eq_empty_of_forall_notMem fun j h =>
    Nat.not_lt_of_ge (ht.trans (Nat.le_add_right _ _)) (mem_filter.mp h).2.2)

theorem fix_one (v : V) (W : Batch V) {a : Duo} (h : W.Pair G v a) :
    fixCount G v W 1 ≤ a.1 := by
  refine le_trans (card_le_card ?_) h.1
  intro j hj
  obtain ⟨h1,h2,h3⟩ := mem_filter.mp hj
  exact mem_filter.mpr ⟨h1,h2,by omega⟩

theorem fix_zero (v : V) (W : Batch V) {a : Duo} (h : W.Pair G v a) :
    fixCount G v W 0 ≤ a.1+a.2 := by
  let := Classical.typeDecidableEq W.I
  have he : (W.slots.filter fun j => v ∉ W.pull j ∧ 0 + cnt G v (W.pull j) < 2) ⊆
      W.on G v 0 ∪ W.on G v 1 := by
    intro j hj
    obtain ⟨h1,h2,h3⟩ := mem_filter.mp hj
    rcases (show cnt G v (W.pull j)=0 ∨ cnt G v (W.pull j)=1 by omega) with he|he
    · exact mem_union_left _ (mem_filter.mpr ⟨h1,h2,he⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨h1,h2,he⟩)
  exact (card_le_card he).trans ((card_union_le _ _).trans (Nat.add_le_add h.1 h.2))

theorem per_line (v : V) (W : Batch V) (z : Vec)
    (h : W.Pair G v (s.full p i z)) :
    let k := touch s.r i p.mask
    let b := s.line i z (z 0) p
    p.weight * fixCount G v W k ≤ b.1 + b.2 ∧
    p.weight * fixCount G v W (1+k) ≤ b.1 := by
  by_cases h0 : touch s.r i p.mask=0
  · have h1 := Nat.mul_le_mul_left p.weight (fix_zero G v W h)
    have h2 := Nat.mul_le_mul_left p.weight (fix_one G v W h)
    simp only [line,tailCell,h0,ite_true,Shape.con,full,add_zero] at h1 h2 ⊢
    constructor
    · exact h1.trans_eq (by ring)
    · exact h2.trans_eq (by ring)
  by_cases h1 : touch s.r i p.mask=1
  · have h2 := Nat.mul_le_mul_left p.weight (fix_one G v W h)
    simp only [line,tailCell,h1,ite_true,Shape.con,full,one_ne_zero,ite_false,
      zero_mul,zero_add,add_zero] at h2 ⊢
    constructor
    · exact h2.trans_eq (by ring)
    · rw [fix_none _ _ _ (by omega),mul_zero]
  have ht : 2 ≤ touch s.r i p.mask := by omega
  dsimp only
  rw [fix_none _ _ _ ht,fix_none _ _ _ (show 2 ≤ 1 + touch s.r i p.mask by omega)]
  simp

variable (A : Partition V)

def totalFix (s : Shape) (c : Book) (v : V) (f : ℕ) :=
    lsum (fun p => p.weight * fixCount G v (s.roll A p) (f+touch s.r i p.mask)) c.plans

theorem fix_total [Fintype V] {c : Book} (ha : s.check c = true) (hi : i < s.width) (hn : 0 < s.size i)
    (v : V) (hd : ∀ i j, i ≠ j → Disjoint (A i) (A j))
    (hA : ∀ j, j < s.width → ((A j).erase v).card = s.limit i j)
    (f : ℕ) (he : G.degree v = s.offset i (distribution G A v) + distribution G A v 0 + f) :
    totalFix i G A s c v f ≤ c.rate (G.degree v) + c.fee i := by
  let z := distribution G A v
  have hz : ∀ j, j < s.width → z j ≤ s.limit i j := by
    intro j hj
    rw [← hA _ hj]
    apply card_le_card
    intro x hx
    obtain ⟨h1,h2⟩ := mem_filter.mp hx
    exact mem_erase.mpr ⟨h2.ne.symm,h1⟩
  have hw := record i ha hi hn z hz
  have hc (p : Plan) := per_line p i G v _ z (roll_pair G s A p hd i v hA)
  rw [he]
  unfold totalFix
  rcases (show f=0 ∨ f=1 ∨ 2≤f by omega) with rfl|rfl|hf
  · simp only [zero_add,add_zero]
    refine le_trans ?_ hw.1
    rw [tally_fst,tally_snd,← lsum_add]
    exact lsum_le _ _ _ fun p _ => (hc p).1
  · refine le_trans ?_ hw.2
    rw [tally_fst]
    exact lsum_le _ _ _ fun p _ => (hc p).2
  · have heq : ∀ p : Plan, p.weight * fixCount G v (s.roll A p)
        (f+touch s.r i p.mask) = 0 := by
      intro p
      rw [fix_none _ _ _ (by omega),mul_zero]
    simp_rw [heq]
    have hu : lsum (fun _ : Plan => 0) c.plans = 0 := by
      induction c.plans with
      | nil => rfl
      | cons p ps ih => rw [lsum,ih]
    rw [hu]
    exact Nat.zero_le _

#print axioms record
#print axioms fix_total

end Shape
end WoW389.Probe
