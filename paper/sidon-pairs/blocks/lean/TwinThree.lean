import TwinTrio
namespace JointGrid.Whole
open Finset JointGrid.Rulers JointGrid.Multi
open scoped Classical
noncomputable section
set_option maxHeartbeats 2100000
variable {ι : Type*}

def AllThree (V : Finset ℕ) (r : ι → ℕ) (U : Finset ι) (x : ι → ℝ) :=
  ∀ i j k : ι, i ≠ j → i ≠ k → j ≠ k → ({i,j,k} : Finset ι)=U → AllSides V r i j k x

theorem payThree {U : Finset ι} (h : U.card=3) (V : Finset ℕ) (r : ι → ℕ) :
    Pay ((24*(V.card+2)) • once U) (AllThree V r U) := by
  obtain ⟨a,b,c,hab,hac,hbc,rfl⟩ := card_eq_three.mp h
  have h1 := paySides hab hac hbc r V
  have h2 := paySides hac hab hbc.symm r V
  have h3 := paySides hbc hab.symm hac.symm r V
  rw [show ({a,c,b} : Finset ι)={a,b,c} by ext;simp;tauto] at h2
  rw [show ({b,c,a} : Finset ι)={a,b,c} by ext;simp;tauto] at h3
  rw [show 24*(V.card+2)=8*(V.card+2)+8*(V.card+2)+8*(V.card+2) by omega]
  apply ((h1.pack h2).pack h3).mono
  rintro x ⟨⟨h1,h2⟩,h3⟩ i j k hij hik hjk he
  have hx {u} (hu : u ∈ ({i,j,k} : Finset ι)) : u=a ∨ u=b ∨ u=c := by
    simpa only [he,mem_insert,mem_singleton] using hu
  have hi := hx (show i ∈ ({i,j,k} : Finset ι) by simp)
  have hj := hx (show j ∈ ({i,j,k} : Finset ι) by simp)
  have hk := hx (show k ∈ ({i,j,k} : Finset ι) by simp)
  have ha := swapSides h1
  have hb := swapSides h2
  have hc := swapSides h3
  grind

#print axioms payThree
end
end JointGrid.Whole
