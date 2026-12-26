import Six389

/-! The mixed change in one vertex cost is an incident first difference,
an internal second difference, or zero. -/
open Finset SimpleGraph
namespace WoW389.Lottery
noncomputable section
open Pri.Arith
variable {V : Type} [DecidableEq V]

def unit (i k : ℕ) := (if i=1 then alpha else 0) + due i k

def delta (v x y : V) (A : Finset V) (i k : ℕ) :=
  if v=x then if y ∈ A then diff k - diff (k+1) else 0
  else if v=y then if x ∈ A then diff k - diff (k+1) else 0
  else if x ∈ A ∧ y ∈ A then bend i k else 0

def less (A : Finset V) (x y : V) := (A.erase x).erase y
def one (x : V) (A : Finset V) : ℕ := if x ∈ A then 1 else 0

theorem unit_delta (v x y : V) (A : Finset V) (i k : ℕ)
    (hv : v ∉ A) (hne : x ≠ y) (hi : v=x ∨ v=y → i=1) :
    unit i (k + one y A + one x A) - unit (if v=x then 0 else i) (k + one y A) -
      (unit (if v=y then 0 else i) (k + one x A) - unit (if v=x ∨ v=y then 0 else i) k) =
      delta v x y A i k := by
  by_cases hx : v=x
  · subst x
    rw [hi (Or.inl rfl)]
    by_cases hy : y ∈ A <;> simp [unit,one,delta,diff,hv,hne,hy]; ring
  by_cases hy : v=y
  · subst y
    rw [hi (Or.inr rfl)]
    by_cases he : x ∈ A <;> simp [unit,one,delta,diff,hv,hx,he]; ring
  by_cases h1 : x ∈ A <;> by_cases h2 : y ∈ A <;>
    simp [unit,one,delta,bend,hx,hy,h1,h2]; ring

theorem hit_erase {A S : Finset V} {x : V} (hx : x ∈ S) :
    hits A S = hits (A.erase x) S + one x A := by
  by_cases ha : x ∈ A
  · have h := hits_more (notMem_erase x A) S
    rw [insert_erase ha,ite_eq_left hx] at h
    exact h.trans (by rw [one,ite_eq_left ha])
  · simp [one,ha,erase_eq_of_notMem]

theorem hit_absent {A S : Finset V} {x : V} (hx : x ∉ S) :
    hits A S = hits (A.erase x) S := by
  unfold hits
  congr 1
  ext y
  simp
  grind

theorem hit_ignore {A S : Finset V} {x : V} (hx : x ∉ A) :
    hits A (S.erase x) = hits A S := by
  unfold hits
  congr 1
  ext y
  simp
  grind

variable [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem mixed_both (v x y : V) (X : Finset V) (hx : x ∈ X) (hy : y ∈ X) (hne : x ≠ y) :
    mixed x y (entry G v) X =
      delta v x y (G.neighborFinset v) (Tree.mark X v)
        (hits (less (G.neighborFinset v) x y) X) := by
  let A := G.neighborFinset v
  have hv : v ∉ A := by simp [A]
  have he : ∀ S : Finset V, entry G v S = unit (Tree.mark S v) (hits A S) := by
    intro S
    rw [entry_eq,count_hits]
    by_cases h : v ∈ S <;> simp [unit,Tree.mark,h,ind,A]
  let B := less A x y
  have h1 : x ∉ B := by simp [B,less]
  have h2 : y ∉ B := by simp [B,less]
  have ho : one y (A.erase x) = one y A := by simp [one,hne.symm]
  have h0 : hits A X = hits B X + one y A + one x A := by
    rw [hit_erase hx,hit_erase (A := A.erase x) hy,ho]; rfl
  have hx' : hits A (X.erase x) = hits B X + one y A := by
    rw [hit_absent (notMem_erase _ _),hit_erase (mem_erase.mpr ⟨hne.symm,hy⟩),ho]
    exact congrArg (· + one y A) (hit_ignore h1)
  have hy' : hits A (X.erase y) = hits B X + one x A := by
    rw [hit_erase (mem_erase.mpr ⟨hne,hx⟩),hit_absent (A := A.erase x) (notMem_erase _ _)]
    exact congrArg (· + one x A) (hit_ignore h2)
  have hz : hits A ((X.erase x).erase y) = hits B X := by
    rw [hit_absent (show x ∉ (X.erase x).erase y by simp),
      hit_absent (A := A.erase x) (notMem_erase _ _)]
    change hits B _ = _
    rw [hit_ignore h2,hit_ignore h1]
  have mf : ∀ S : Finset V, ∀ a, Tree.mark (S.erase a) v =
      if v=a then 0 else Tree.mark S v := by
    intro S a
    by_cases ha : v=a <;> simp [Tree.mark,ha]
  have mh : v=x ∨ v=y → Tree.mark X v=1 := by
    rintro (rfl|rfl) <;> simp [Tree.mark,hx,hy]
  have mm : Tree.mark ((X.erase x).erase y) v =
      if v=x ∨ v=y then 0 else Tree.mark X v := by
    rw [mf,mf]; split_ifs <;> tauto
  rw [mixed,he,he,he,he,h0,hx',hy',hz,mm,mf,mf]
  exact unit_delta v x y A _ _ hv hne mh

theorem mixed_formula {F : Finset V} (v x y : V) (X : Finset V)
    (hx : x ∉ F) (hy : y ∉ F) (hne : x ≠ y) :
    mixed x y (fun S => entry G v (F ∪ S)) X =
      ind (x ∈ X ∧ y ∈ X) *
        delta v x y (G.neighborFinset v) (Tree.mark (F ∪ X) v)
          (hits (less (G.neighborFinset v) x y) (F ∪ X)) := by
  by_cases h : x ∈ X ∧ y ∈ X
  · rw [ind_true _ h,one_mul,← mixed_both G v x y _ (mem_union_right _ h.1)
      (mem_union_right _ h.2) hne]
    have he : ∀ S, (F ∪ S).erase x = F ∪ S.erase x := by
      intro S; ext; simp; grind
    have he' : ∀ S, (F ∪ S).erase y = F ∪ S.erase y := by
      intro S; ext; simp; grind
    simp only [mixed,he,he']
  · rw [mixed_zero _ (not_and_or.mp h),ind_false _ h,zero_mul]

#print axioms mixed_formula
end
end WoW389.Lottery
