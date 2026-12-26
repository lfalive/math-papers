import Leading
namespace JointGrid.Multi
open Finset MvPolynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {ι : Type*}

def Pay (n : Index ι) (P : (ι → ℝ) → Prop) : Prop :=
  ∃ f p q : Pol ι, Mirror n p q ∧ p ≠ 0 ∧ Lead n.degree f (p*q) ∧
    ∀ x, eval x f ≠ 0 → P x

variable {n m : Index ι} {P Q : (ι → ℝ) → Prop}

lemma Pay.unit : Pay (0 : Index ι) (fun _ => True) :=
  ⟨1,1,1,Mirror.unit,one_ne_zero,by simpa using (Lead.unit (ι:=ι)),fun _ _ => trivial⟩

lemma Pay.mono (h : Pay n P) (himp : ∀ x, P x → Q x) : Pay n Q := by
  obtain ⟨f,p,q,h1,h2,h3,h4⟩ := h
  exact ⟨f,p,q,h1,h2,h3,fun x h => himp x (h4 x h)⟩

theorem Pay.and (h : Pay n P) (k : Pay m Q) :
    Pay (n+m) (fun x => P x ∧ Q x) := by
  obtain ⟨f,p,q,h1,h2,h3,h4⟩ := h
  obtain ⟨g,u,v,k1,k2,k3,k4⟩ := k
  refine ⟨f*g,p*u,q*v,h1.mul k1,mul_ne_zero h2 k2,?_,?_⟩
  · rw [map_add, mul_mul_mul_comm p u q v]
    exact h3.mul k3
  intro x hx
  rw [map_mul] at hx
  exact ⟨h4 _ (left_ne_zero_of_mul hx),k4 _ (right_ne_zero_of_mul hx)⟩

theorem Pay.all {J : Type*} {p : J → Index ι} {A : J → (ι → ℝ) → Prop}
    (S : Finset J) (h : ∀ j ∈ S, Pay (p j) (A j)) :
    Pay (∑ j ∈ S, p j) (fun x => ∀ j ∈ S, A j x) := by
  induction S using Finset.induction with
  | empty => simpa using (Pay.unit (ι:=ι))
  | @insert i S hi ih =>
    rw [sum_insert hi]
    exact ((h i (mem_insert_self _ _)).and (ih (fun j hj => h j (mem_insert_of_mem hj)))).mono
      (by simp)

theorem Pay.select [Finite ι] (h : Pay n P) (S : ι → Finset ℝ)
    (hb : ∀ i, n i < (S i).card) : ∃ x, (∀ i, x i ∈ S i) ∧ P x := by
  obtain ⟨f,p,q,h1,h2,h3,h4⟩ := h
  have hne : f.coeff n ≠ 0 := (h3.match_at _ rfl).symm ▸ (h1.central h2).ne'
  have hd : f.totalDegree = n.degree :=
    le_antisymm h3.lower (le_totalDegree (mem_support_iff.mpr hne))
  obtain ⟨x,hx,he⟩ := combinatorial_nullstellensatz_exists_eval_ne_zero f _ hne hd S hb
  exact ⟨x,hx,h4 x he⟩

#print axioms Pay.and
#print axioms Pay.all
#print axioms Pay.select
end
end JointGrid.Multi
