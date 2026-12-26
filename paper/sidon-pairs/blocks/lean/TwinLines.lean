import TwinPoint
import PairBlock
namespace JointGrid.Whole
open Finset JointGrid.Rulers JointGrid.Multi
open scoped Classical
noncomputable section
set_option maxHeartbeats 2100000
variable {ι : Type*}

structure Duo (V S : Finset ℕ) (i j : ℕ) (u v : ℝ) : Prop where
  clear : ∀ a b : ℕ, u = a → v = b → Unblocked V a b
  target : ∀ t ∈ S, u + v ≠ t
  opposite : 2*(u+v) ≠ (i:ℝ)+j
  left : ∀ w ∈ V, 2*u+v ≠ (i:ℝ)+w
  right : ∀ w ∈ V, 2*v+u ≠ (j:ℝ)+w
  left3 : 3*u+v ≠ 2*(i:ℝ)
  right3 : 3*v+u ≠ 2*(j:ℝ)

lemma Duo.swap {V S : Finset ℕ} {i j : ℕ} {u v : ℝ} (h : Duo V S i j u v) :
    Duo V S j i v u := by
  refine ⟨fun a b ha hb => unblock_swap (h.clear _ _ hb ha),?_,?_,h.right,h.left,h.right3,h.left3⟩
  · intro t ht
    rw [add_comm]
    exact h.target _ ht
  · rw [add_comm v,add_comm (j:ℝ)]
    exact h.opposite

def duoPrice (V S : Finset ℕ) := (cross V).card + S.card + 1 + V.card + V.card + 1 + 1

lemma duo_one {i j : ι} (h : i ≠ j) (r : ι → ℕ) (V S : Finset ℕ) (b : Bool) :
    Pay (duoPrice V S • once {i,j}) (fun x =>
      Duo V S (r i) (r j) (val r x i false) (val r x j b) ∧
      Duo V S (r j) (r i) (val r x j (!b)) (val r x i true)) := by
  let R (a d c e : ℝ) := fun x : ι → ℝ =>
    a * val r x i false + d * val r x j b ≠ c ∧
    a * val r x j (!b) + d * val r x i true ≠ e
  have base (a d c e : ℝ) (ha : a ≠ 0) : Pay (1 • once {i,j}) (R a d c e) := by
    rw [one_smul]
    exact paired h _ _ ha _ _
  have many {J : Type} (T : Finset J) (a d c e : J → ℝ) (ha : ∀ t ∈ T, a t ≠ 0) :
      Pay (T.card • once {i,j}) (fun x => ∀ t ∈ T, R (a t) (d t) (c t) (e t) x) := by
    simpa using (Pay.repeatN T (A := fun t => R (a t) (d t) (c t) (e t))
      (fun t ht => base _ _ _ _ (ha t ht)))
  have h1 := many (J:=Eqn) (cross V) (fun t => t.1) (fun t => t.2.1) (fun t => t.2.2)
    (fun t => t.2.2) (by
      intro t ht
      exact_mod_cast (cross_proper V t ht).1)
  have h2 := many S (fun _ => 1) (fun _ => 1) (fun t => t) (fun t => t) (by simp)
  have h3 := base 2 2 (r i+(r j:ℝ)) (r j+(r i:ℝ)) (by norm_num)
  have h4 := many V (fun _ => 2) (fun _ => 1) (fun t => r i+(t:ℝ)) (fun t => r j+(t:ℝ)) (by simp)
  have h5 := many V (fun _ => 1) (fun _ => 2) (fun t => r j+(t:ℝ)) (fun t => r i+(t:ℝ)) (by simp)
  have h6 := base 3 1 (2*(r i:ℝ)) (2*(r j:ℝ)) (by norm_num)
  have h7 := base 1 3 (2*(r j:ℝ)) (2*(r i:ℝ)) (by norm_num)
  apply ((((((h1.pack h2).pack h3).pack h4).pack h5).pack h6).pack h7).mono
  rintro x ⟨⟨⟨⟨⟨⟨a,c⟩,d⟩,e⟩,f⟩,g⟩,k⟩
  simp only [R,one_mul] at a c d e f g k
  constructor
  · refine ⟨?_,fun t ht => (c t ht).1,?_,fun w hw => (e w hw).1,?_,g.1,?_⟩
    · intro u v hu hv
      apply unblocked
      intro t ht
      have he := (a t ht).1
      rw [hu,hv] at he
      exact line_cast he
    · rw [mul_add]; exact d.1
    · intro w hw
      rw [add_comm]
      exact (f w hw).1
    · rw [add_comm]
      exact k.1
  · refine ⟨?_,fun t ht => (c t ht).2,?_,fun w hw => (e w hw).2,?_,g.2,?_⟩
    · intro u v hu hv
      apply unblocked
      intro t ht
      have he := (a t ht).2
      rw [hu,hv] at he
      exact line_cast he
    · rw [mul_add]; exact d.2
    · intro w hw
      rw [add_comm]
      exact (f w hw).2
    · rw [add_comm]
      exact k.2

#print axioms duo_one
end
end JointGrid.Whole
