import RulerBase
open Finset
open scoped Classical
noncomputable section
namespace JointGrid.Rulers

abbrev Eqn := ℤ × ℤ × ℤ
def cross (V : Finset ℕ) : Finset Eqn :=
  ((({(1,-1,0)} ∪ (triangle V).image (fun t : ℕ × ℕ => (1,1,((t.1:ℤ)+t.2)))) ∪
    V.offDiag.image (fun t : ℕ × ℕ => (1,-1,(t.1:ℤ)-t.2))) ∪
    V.image (fun z : ℕ => (2,-1,(z:ℤ)))) ∪
    V.image (fun z : ℕ => (-1,2,(z:ℤ)))

def miss (s : Finset Eqn) (x y : ℕ) :=
  ∀ e ∈ s, e.1*(x:ℤ)+e.2.1*(y:ℤ) ≠ e.2.2

def proper (s : Finset Eqn) := ∀ e ∈ s, e.1 ≠ 0 ∧ e.2.1 ≠ 0

lemma cross_proper (V : Finset ℕ) : proper (cross V) := by
  intro e he
  simp only [cross,mem_union,mem_singleton,mem_image] at he
  rcases he with (((rfl|⟨_,_,rfl⟩)|⟨_,_,rfl⟩)|⟨_,_,rfl⟩)|⟨_,_,rfl⟩ <;> norm_num

def cost (n : ℕ) := 3*n^2 + 3*n + 2
lemma cross_bound (V : Finset ℕ) : 2*(cross V).card ≤ cost V.card := by
  have h : (cross V).card ≤ 1+(V.card.choose 2+V.card)+V.offDiag.card+V.card+V.card := by
    unfold cross
    refine (card_union_le _ _).trans (Nat.add_le_add ?_ card_image_le)
    refine (card_union_le _ _).trans (Nat.add_le_add ?_ card_image_le)
    refine (card_union_le _ _).trans (Nat.add_le_add ?_ card_image_le)
    exact (card_union_le _ _).trans (Nat.add_le_add (le_of_eq (card_singleton _))
      (card_image_le.trans (triangle_card _)))
  rw [offDiag_card] at h
  have hh : V.card ≤ V.card*V.card := by
    by_cases hz : V.card = 0
    · simp [hz]
    exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hz)
  have he := Nat.sub_add_cancel hh
  unfold cost
  nlinarith [twice_triangle V.card]

structure Unblocked (V : Finset ℕ) (x y : ℕ) : Prop where
  ne : x ≠ y
  sum : ∀ i ∈ V, ∀ j ∈ V, x+y ≠ i+j
  diff : ∀ i ∈ V, ∀ j ∈ V, x+j ≠ y+i
  left : ∀ i ∈ V, x+x ≠ y+i
  right : ∀ i ∈ V, y+y ≠ x+i

lemma unblocked {V : Finset ℕ} {x y : ℕ} (h : miss (cross V) x y) :
    Unblocked V x y := by
  have dne : x ≠ y := by
    have ht := h (1,-1,0) (by simp [cross])
    norm_num at ht
    omega
  refine ⟨dne,?_,?_,?_,?_⟩
  · intro i hi j hj
    obtain ⟨t,ht,he⟩ := sort_pair hi hj
    have hn := h (1,1,((t.1:ℤ)+t.2)) (by
      simp only [cross,mem_union]
      exact Or.inl (Or.inl (Or.inl (Or.inr (mem_image.mpr ⟨t,ht,rfl⟩)))))
    norm_num at hn
    omega
  · intro i hi j hj
    by_cases hd : i=j
    · omega
    have hn := h (1,-1,(i:ℤ)-j) (by
      simp only [cross,mem_union]
      exact Or.inl (Or.inl (Or.inr (mem_image.mpr ⟨(i,j),mem_offDiag.mpr ⟨hi,hj,hd⟩,rfl⟩))))
    norm_num at hn
    omega
  · intro i hi
    have hn := h (2,-1,i) (mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨i,hi,rfl⟩)))
    norm_num at hn
    omega
  intro i hi
  have hn := h (-1,2,i) (mem_union_right _ (mem_image.mpr ⟨i,hi,rfl⟩))
  norm_num at hn
  omega

def pull (a b : ℕ) (e : Eqn) : Eqn :=
  (e.1,e.2.1,e.1*(2*a)+e.2.1*(2*b)-e.2.2)

lemma miss_pull {a b x y : ℕ} (hx : x < 2*a) (hy : y < 2*b)
    {s : Finset Eqn} (h : miss (s.image (pull a b)) x y) :
    miss s (2*a-x) (2*b-y) := by
  intro e he eq
  have ht := h (pull a b e) (mem_image_of_mem _ he)
  push_cast [Nat.cast_sub hx.le,Nat.cast_sub hy.le] at eq
  apply ht
  dsimp [pull]
  linarith

#print axioms cross_bound
#print axioms unblocked
#print axioms miss_pull
end JointGrid.Rulers
