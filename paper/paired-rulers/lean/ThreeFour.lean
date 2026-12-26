import LinearBlock
namespace JointGrid.Multi
open Finset MvPolynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {ι : Type*}

variable {i j k l : ι}

theorem Pay.three (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (m t : ℝ) :
    Pay (once {i,j,k}) (fun x => x i + x j ≠ m*x k+t) := by
  let a (u : ι) := if u=k then -m else (1:ℝ)
  have h := Pay.linear (S:={i,j,k}) (a:=a) (mem_insert_self i _) (by simp [a,hik]) t
  apply h.mono
  intro x hx he
  apply hx
  simp [a,hij,hik,hjk]
  linarith

theorem Pay.four (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) (t : ℝ) :
    Pay (once {i,j,k,l}) (fun x => x i + x j ≠ x k + x l + t) := by
  let a (u : ι) := if u=k ∨ u=l then (-1:ℝ) else 1
  have h := Pay.linear (S:={i,j,k,l}) (a:=a) (mem_insert_self i _) (by simp [a,hik,hil]) t
  apply h.mono
  intro x hx he
  apply hx
  simp [a,hij,hik,hil,hjk,hjl,hkl]
  linarith

variable {n : Index ι} {P Q : (ι → ℝ) → Prop} {d e : ℕ}

theorem Pay.pack (h : Pay (d • n) P) (k : Pay (e • n) Q) :
    Pay ((d+e) • n) (fun x => P x ∧ Q x) := by
  rw [add_smul]
  exact h.and k

theorem Pay.repeatN {J : Type*} (S : Finset J) {A : J → (ι → ℝ) → Prop}
    (h : ∀ i ∈ S, Pay (d • n) (A i)) :
    Pay ((S.card*d) • n) (fun x => ∀ i ∈ S, A i x) := by
  have ht := Pay.all (p:=fun _ => d • n) S h
  simpa only [sum_const,smul_smul] using ht

#print axioms Pay.three
#print axioms Pay.four
#print axioms Pay.pack
end
end JointGrid.Multi
