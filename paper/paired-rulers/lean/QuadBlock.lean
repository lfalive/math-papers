import ThreeFour
namespace JointGrid.Multi
open Finset MvPolynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {ι : Type*}

def fours (U : Finset ι) (z : ι → ℝ) :=
  ∀ i j k l : ι, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
    ({i,j,k,l} : Finset ι)=U → z i + z j ≠ z k + z l

theorem four_pay {U : Finset ι} (h : U.card=4) (s : ι → ℝ) :
    Pay (3 • once U) (fun x => fours U (x-s)) := by
  obtain ⟨a,b,c,d,hab,hac,had,hbc,hbd,hcd,rfl⟩ := card_eq_four.mp h
  have aux {i j k l : ι} (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
      (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
      Pay (once {i,j,k,l}) (fun x => (x-s) i+(x-s) j ≠ (x-s) k+(x-s) l) := by
    apply (Pay.four hij hik hil hjk hjl hkl (s i+s j-s k-s l)).mono
    intro x hx he
    simp only [Pi.sub_apply] at he
    apply hx
    linarith
  have h1 := aux hab hac had hbc hbd hcd
  have h2 := aux hac hab had hbc.symm hcd hbd
  have h3 := aux had hab hac hbd.symm hcd.symm hbc
  rw [show ({a,c,b,d} : Finset ι)={a,b,c,d} by ext;simp;tauto] at h2
  rw [show ({a,d,b,c} : Finset ι)={a,b,c,d} by ext;simp;tauto] at h3
  rw [show 3 • once ({a,b,c,d} : Finset ι) =
      once {a,b,c,d} + once {a,b,c,d} + once {a,b,c,d} by rw [three_nsmul,add_assoc]]
  apply ((h1.and h2).and h3).mono
  rintro x ⟨⟨h1,h2⟩,h3⟩ i j k l hij hik hil hjk hjl hkl he
  have hx {u} (hu : u ∈ ({i,j,k,l} : Finset ι)) : u=a ∨ u=b ∨ u=c ∨ u=d := by
    simpa only [he,mem_insert,mem_singleton] using hu
  have hi := hx (show i ∈ ({i,j,k,l} : Finset ι) by simp)
  have hj := hx (show j ∈ ({i,j,k,l} : Finset ι) by simp)
  have hk := hx (show k ∈ ({i,j,k,l} : Finset ι) by simp)
  have hl := hx (show l ∈ ({i,j,k,l} : Finset ι) by simp)
  clear he
  generalize x-s=z at *
  grind

#print axioms four_pay
end
end JointGrid.Multi
