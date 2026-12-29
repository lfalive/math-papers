import MidAffine

namespace GoldbachTransfer.Line
open Finset
open scoped Classical
noncomputable section

variable {α : Type} [AddCancelCommMonoid α]

lemma Sidon.sub {S T : Finset α} (h : Sidon S) (hs : T ⊆ S) : Sidon T := by
  exact fun a ha b hb c hc d hd => h a (hs ha) b (hs hb) c (hs hc) d (hs hd)

variable (good : ℕ → Prop) (D : ℕ → ℕ) (t f : ℕ → ℤ)

def active (n : ℕ) : Finset ℕ := (range n).filter (fun i => good i ∧ n ≤ i+D i)
def history (n : ℕ) := (active good D n).biUnion (fun i => pair (f i) (t i))
def future (n : ℕ) := (Ioc n (n+D n)).image t
def before (n : ℕ) := pair (f n) (t n) ∪ history good D t f n

def step (n : ℕ) : Prop :=
  (pair (f n) (t n)).card=2 ∧ Disjoint (pair (f n) (t n)) (history good D t f n) ∧
  Sidon (before good D t f n) ∧
  ∀ a ∈ pair (f n) (t n),∀ b ∈ before good D t f n,a+b ∉ future D t n

lemma active_mem {i n : ℕ} :
    i ∈ active good D n ↔ i<n ∧ good i ∧ n ≤ i+D i := by
  simp [active]

lemma active_card (n : ℕ) (hd : Monotone D) : (active good D n).card ≤ D n := by
  have hs : active good D n ⊆ Ico (n-D n) n := by
    intro i hi
    obtain ⟨h₁,_,h₂⟩ := (active_mem ..).mp hi
    have := hd h₁.le
    exact mem_Ico.mpr ⟨by omega,h₁⟩
  have h := card_le_card hs
  rw [Nat.card_Ico] at h
  omega

lemma history_card (n : ℕ) (hd : Monotone D) : (history good D t f n).card ≤ 2*D n := by
  rw [history]
  have h := card_biUnion_le_card_mul (active good D n) (fun i => pair (f i) (t i)) 2
    (fun _ _ => card_le_two)
  have h' := active_card good D n hd
  omega

lemma future_card (n : ℕ) : (future D t n).card ≤ D n := by
  refine card_image_le.trans ?_
  rw [Nat.card_Ioc]
  omega

lemma history_mem {i n : ℕ} (hi : i ∈ active good D n) {x : ℤ} (hx : x ∈ pair (f i) (t i)) :
    x ∈ history good D t f n := mem_biUnion.mpr ⟨i,hi,hx⟩

lemma older {i j : ℕ} (hi : good i) (hij : i ≤ j) (hd : j ≤ i+D i)
    {x : ℤ} (hx : x ∈ pair (f i) (t i)) : x ∈ before good D t f j := by
  rcases hij.eq_or_lt with rfl|h
  · exact mem_union_left _ hx
  exact mem_union_right _ (history_mem _ _ _ _ ((active_mem ..).mpr ⟨h,hi,hd⟩) hx)

lemma history_sidon (n : ℕ) (h : ∀ i < n,good i → step good D t f i) :
    Sidon (history good D t f n) := by
  by_cases ha : (active good D n).Nonempty
  · let j := (active good D n).max' ha
    obtain ⟨hj,hg,_⟩ := (active_mem ..).mp (max'_mem _ ha)
    refine (h j hj hg).2.2.1.sub ?_
    intro x hx
    obtain ⟨i,hi,hx'⟩ := mem_biUnion.mp hx
    obtain ⟨_,hi',hd⟩ := (active_mem ..).mp hi
    exact older _ _ _ _ hi' (le_max' _ _ hi) (hj.le.trans hd) hx'
  rw [history,not_nonempty_iff_eq_empty.mp ha]
  simp [Sidon]

lemma history_avoid (n : ℕ) (h : ∀ i < n,good i → step good D t f i) :
    ∀ x ∈ history good D t f n,∀ y ∈ history good D t f n,x+y ≠ t n := by
  have aux : ∀ i ∈ active good D n,∀ j ∈ active good D n,i ≤ j →
      ∀ x ∈ pair (f i) (t i),∀ y ∈ pair (f j) (t j),y+x ≠ t n := by
    intro i hi j hj hij x hx y hy he
    obtain ⟨_,hi',hd⟩ := (active_mem ..).mp hi
    obtain ⟨hj',hg,hd'⟩ := (active_mem ..).mp hj
    apply (h _ hj' hg).2.2.2 y hy x (older _ _ _ _ hi' hij (hj'.le.trans hd) hx)
    rw [he]
    exact mem_image_of_mem t (mem_Ioc.mpr ⟨hj',hd'⟩)
  intro x hx y hy
  obtain ⟨i,hi,hx'⟩ := mem_biUnion.mp hx
  obtain ⟨j,hj,hy'⟩ := mem_biUnion.mp hy
  rcases le_total i j with hij|hij
  · rw [add_comm]; exact aux i hi j hj hij x hx' y hy'
  exact aux j hj i hi hij y hy' x hx'

def window (a : ℕ) := (Icc a (a+D a)).filter good

def pool (a : ℕ) := (window good D a).biUnion fun i => pair (f i) (t i)

theorem all_windows (hd : Monotone D) (hs : ∀ n,good n → step good D t f n) (a : ℕ) :
    (pool good D t f a).card = 2*(window good D a).card ∧ Sidon (pool good D t f a) := by
  have aux : ∀ i ∈ window good D a,∀ j ∈ window good D a,i ≤ j → j ≤ i+D i := by
    intro i hi j hj _
    have hl := (mem_Icc.mp (mem_filter.mp hi).1).1
    have hu := (mem_Icc.mp (mem_filter.mp hj).1).2
    have := hd hl
    omega
  have disj : ∀ i ∈ window good D a,∀ j ∈ window good D a,i < j →
      Disjoint (pair (f i) (t i)) (pair (f j) (t j)) := by
    intro i hi j hj hlt
    apply Disjoint.symm
    refine (hs j (mem_filter.mp hj).2).2.1.mono_right ?_
    exact fun _ hx => history_mem _ _ _ _ ((active_mem ..).mpr
      ⟨hlt,(mem_filter.mp hi).2,aux i hi j hj hlt.le⟩) hx
  constructor
  · rw [pool,card_biUnion]
    · rw [sum_congr (rfl : window good D a = _) (fun i hi => (hs i (mem_filter.mp hi).2).1)]
      simp [mul_comm]
    intro i hi j hj hne
    rcases lt_or_gt_of_ne hne with h|h
    · exact disj i hi j hj h
    exact (disj j hj i hi h).symm
  by_cases ha : (window good D a).Nonempty
  · let j := (window good D a).max' ha
    have hj : j ∈ window good D a := max'_mem _ ha
    refine (hs j (mem_filter.mp hj).2).2.2.1.sub ?_
    intro x hx
    obtain ⟨i,hi,hx'⟩ := mem_biUnion.mp hx
    have hij : i ≤ j := le_max' _ _ hi
    exact older _ _ _ _ (mem_filter.mp hi).2 hij (aux i hi j hj hij) hx'
  rw [pool,not_nonempty_iff_eq_empty.mp ha]
  simp [Sidon]

end
end GoldbachTransfer.Line

#print axioms GoldbachTransfer.Line.history_sidon
#print axioms GoldbachTransfer.Line.history_avoid
#print axioms GoldbachTransfer.Line.all_windows
