import WdWord

/-! Each binary choice at vertex i connects its two incoming edges
to its two outgoing edges in one of two possible orders. -/
open Finset
namespace BinaryDictionary

def gear (M : ℕ) (A : Finset ℕ) (x : ℕ) : ℕ :=
  if (x/2 ∈ A ↔ x%2=0) then x/2+M else x/2

def tour (M : ℕ) (A : Finset ℕ) (x : ℕ) : ℕ → ℕ
  | 0 => x
  | n+1 => gear M A (tour M A x n)

variable {M x y n j : ℕ} {A : Finset ℕ}

theorem gear_range (hx : x<2*M) : gear M A x < 2*M := by
  unfold gear
  split <;> omega

theorem gear_inj (hx : x<2*M) (hy : y<2*M)
    (e : gear M A x = gear M A y) : x=y := by
  have he : x/2=y/2 := by
    unfold gear at e
    split at e <;> split at e <;> omega
  unfold gear at e
  rw [he] at e
  by_cases h : y/2∈A <;> simp only [h,true_iff,false_iff] at e <;>
    split at e <;> split at e <;> omega

theorem tour_range (hx : x<2*M) : tour M A x n < 2*M := by
  induction n with
  | zero => exact hx
  | succ _ ih => exact gear_range ih

theorem tour_add (M : ℕ) (A : Finset ℕ) (x j n : ℕ) :
    tour M A x (j+n) = tour M A (tour M A x j) n := by
  induction n with
  | zero => rfl
  | succ _ ih => exact congrArg (gear M A) ih

theorem tour_first (M : ℕ) (A : Finset ℕ) (x n : ℕ) :
    tour M A x (n+1) = tour M A (gear M A x) n := by
  rw [Nat.add_comm n 1,tour_add]
  rfl

theorem tour_cancel (hx : x<2*M) (hy : y<2*M)
    (e : tour M A x n = tour M A y n) : x=y := by
  induction n with
  | zero => exact e
  | succ n ih => exact ih (gear_inj (tour_range hx) (tour_range hy) e)

theorem tour_repeat (hx : x<2*M) (hj : j<n)
    (e : tour M A x j = tour M A x n) : tour M A x (n-j)=x := by
  have h1 : tour M A x (n-j+j) = tour M A x j := by
    rw [Nat.sub_add_cancel (by omega)]
    exact e.symm
  rw [tour_add] at h1
  exact tour_cancel (tour_range hx) hx h1

theorem tour_back (A : Finset ℕ) (hx : x<2*M) :
    ∃ t < 2*M, tour M A (gear M A x) t = x := by
  obtain ⟨i,hi,j,hj,hne,h⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (s:=range (2*M+1)) (t:=range (2*M)) (f:=tour M A x)
    (by simp [card_range]) (fun _ _ => mem_range.mpr (tour_range hx))
  rw [mem_range] at hi hj
  rcases lt_or_gt_of_ne hne with hlt|hlt
  · exact ⟨j-i-1,by omega,by rw [←tour_first,show j-i-1+1=j-i by omega]
                             exact tour_repeat hx hlt h⟩
  · exact ⟨i-j-1,by omega,by rw [←tour_first,show i-j-1+1=i-j by omega]
                             exact tour_repeat hx hlt h.symm⟩

def circuit (M : ℕ) (A : Finset ℕ) : Finset ℕ :=
  (range (2*M)).image (tour M A 0)

theorem circuit_sub (hm : 0<M) : circuit M A ⊆ range (2*M) := by
  intro x ha
  obtain ⟨_,_,rfl⟩ := mem_image.mp ha
  exact mem_range.mpr (tour_range (by omega))

theorem origin (hm : 0<M) : 0 ∈ circuit M A :=
  mem_image.mpr ⟨0,mem_range.mpr (by omega),rfl⟩

theorem stable (hx : x<2*M) : gear M A x ∈ circuit M A ↔ x ∈ circuit M A := by
  have h0 : 0 < 2*M := by omega
  obtain ⟨t,ht,he⟩ := tour_back A h0
  have wrap := (tour_first M A 0 t).trans he
  constructor
  · intro h
    obtain ⟨n,hn,h⟩ := mem_image.mp h
    rw [mem_range] at hn
    cases n with
    | zero =>
      have he : gear M A (tour M A 0 t) = gear M A x := wrap.trans h
      exact mem_image.mpr ⟨t,mem_range.mpr ht,gear_inj (tour_range h0) hx he⟩
    | succ n =>
      exact mem_image.mpr ⟨n,mem_range.mpr (by omega),gear_inj (tour_range h0) hx h⟩
  · intro h
    obtain ⟨n,hn,rfl⟩ := mem_image.mp h
    rw [mem_range] at hn
    by_cases h : n+1 < 2*M
    · exact mem_image.mpr ⟨n+1,mem_range.mpr h,rfl⟩
    · have eq : n+1 = (t+1)+(n-t) := by omega
      change tour M A 0 (n+1) ∈ circuit M A
      rw [eq,tour_add,wrap]
      exact mem_image.mpr ⟨n-t,mem_range.mpr (by omega),rfl⟩

theorem stable_tour (hx : x<2*M) : tour M A x n ∈ circuit M A ↔ x ∈ circuit M A := by
  induction n with
  | zero => rfl
  | succ _ ih => exact (stable (tour_range hx)).trans ih

end BinaryDictionary

#print axioms BinaryDictionary.gear_range
#print axioms BinaryDictionary.gear_inj
#print axioms BinaryDictionary.tour_range
#print axioms BinaryDictionary.tour_add
#print axioms BinaryDictionary.tour_first
#print axioms BinaryDictionary.tour_cancel
#print axioms BinaryDictionary.tour_repeat
#print axioms BinaryDictionary.tour_back
#print axioms BinaryDictionary.circuit_sub
#print axioms BinaryDictionary.origin
#print axioms BinaryDictionary.stable
#print axioms BinaryDictionary.stable_tour
