import OldPairs
import ThreeFour
namespace JointGrid.Multi
open Finset MvPolynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {ι : Type*}

open JointGrid.Rulers

lemma unblock_swap {V : Finset ℕ} {x y : ℕ} (h : Unblocked V x y) :
    Unblocked V y x := by
  refine ⟨h.ne.symm,?_,?_,h.right,h.left⟩
  · intro i hi j hj
    rw [add_comm y x]
    exact h.sum _ hi _ hj
  intro i hi j hj
  exact (h.diff j hj i hi).symm

def pair_ok (r : ι → ℕ) (T : Finset ℕ) (f : ℕ → ℕ) (i j : ι) (x : ι → ℝ) :=
  ∀ a b : ℕ, x i = a → x j = b → a < 2*r i → b < 2*r j →
    Unblocked (T.image f) a b ∧ Unblocked (T.image (second f)) (2*r i-a) (2*r j-b)

lemma pair_ok_swap {r : ι → ℕ} {T : Finset ℕ} {f : ℕ → ℕ} {i j : ι} {x : ι → ℝ}
    (h : pair_ok r T f i j x) : pair_ok r T f j i x := by
  intro a b ha hb a1 b1
  obtain ⟨h1,h2⟩ := h b a hb ha b1 a1
  exact ⟨unblock_swap h1,unblock_swap h2⟩

lemma slot_ab (f g : ℕ → ℕ) (t : Slot) :
    (build f t).1 ≠ 0 ∧ (build f t).1 = (build g t).1 ∧
      (build f t).2.1 = (build g t).2.1 := by
  rcases t with _|(_|(_|(_|_))) <;> norm_num [build]

def block_line (e : Eqn) (x y : ℝ) := e.1*x+e.2.1*y ≠ (e.2.2:ℝ)

lemma line_cast {e : Eqn} {a b : ℕ} (h : block_line e a b) :
    e.1*(a:ℤ)+e.2.1*(b:ℤ) ≠ e.2.2 := by
  intro he
  apply h
  exact_mod_cast he

theorem pay_pair {i j : ι} (hij : i ≠ j) (r : ι → ℕ) (T : Finset ℕ) (f : ℕ → ℕ) :
    Pay ((slots T).card • once {i,j}) (pair_ok r T f i j) := by
  let E (t : Slot) := build f t
  let G (t : Slot) := pull (r j) (r i) (build (second f) t)
  let A (t : Slot) (x : ι → ℝ) :=
    block_line (E t) (x i) (x j) ∧ block_line (G t) (x j) (x i)
  have he (t : Slot) : Pay (tick i + tick j) (A t) := by
    obtain ⟨ha,h1,h2⟩ := slot_ab f (second f) t
    have hb : ((E t).1:ℝ) ≠ 0 := by exact_mod_cast ha
    apply (Pay.pair (b:=((E t).2.1:ℝ)) hij hb ((E t).2.2:ℝ) ((G t).2.2:ℝ)).mono
    intro x hx
    refine ⟨hx.1,?_⟩
    unfold block_line
    rw [show (G t).1=(E t).1 from h1.symm,show (G t).2.1=(E t).2.1 from h2.symm]
    exact hx.2
  have ht := Pay.all (p:=fun _ => tick i + tick j) (A:=A) (slots T) (fun t _ => he t)
  rw [sum_const] at ht
  rw [once,sum_insert (by simpa using hij),sum_singleton]
  apply ht.mono
  intro x hx a b ha hb h1 h2
  constructor
  · apply unblocked
    intro e hm
    obtain ⟨t,ht,rfl⟩ := mem_image.mp (slot_cover T f hm)
    have hg := (hx t ht).1
    rw [ha,hb] at hg
    exact line_cast hg
  apply unblock_swap
  apply unblocked
  apply miss_pull h2 h1
  intro e hm
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hm
  obtain ⟨t,ht,rfl⟩ := mem_image.mp (slot_cover T (second f) hv)
  have hg := (hx t ht).2
  rw [ha,hb] at hg
  exact line_cast hg

#print axioms pay_pair
end
end JointGrid.Multi
