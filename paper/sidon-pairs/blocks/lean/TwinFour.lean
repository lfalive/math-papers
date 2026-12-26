import TwinTrio
import QuadBlock
namespace JointGrid.Whole
open Finset JointGrid.Rulers JointGrid.Multi
open scoped Classical
noncomputable section
set_option maxHeartbeats 2100000
variable {ι : Type*}

def CrossFour (r : ι → ℕ) (x : ι → ℝ) (i j k l : ι) :=
  ∀ s t b d, val r x i s + val r x j t ≠ val r x k b + val r x l d

theorem payQuad {i j k l : ι} (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) (r : ι → ℕ) :
    Pay (16 • once {i,j,k,l}) (fun x => CrossFour r x i j k l) := by
  unfold CrossFour
  rw [show 16=2*(2*(2*(2*1))) by rfl]
  apply orientations
  intro s
  apply orientations
  intro t
  apply orientations
  intro b
  apply orientations
  intro d
  rw [one_smul]
  let a := fun m => if m=i then sign s else if m=j then sign t else if m=k then -sign b else -sign d
  have ha : a i ≠ 0 := by cases s <;> norm_num [a,sign]
  have h := Pay.linear (S:={i,j,k,l}) (mem_insert_self _ _) ha
    (shift (r k) b+shift (r l) d-shift (r i) s-shift (r j) t)
  apply h.mono
  intro x hx he
  apply hx
  simp [a,hij,hik,hil,hjk,hjl,hkl,hij.symm,hik.symm,hil.symm,hjk.symm,hjl.symm,hkl.symm]
  simp only [aff] at he
  linarith

def AllFour (r : ι → ℕ) (U : Finset ι) (x : ι → ℝ) :=
  ∀ y : ι → Bool, fours U (fun i => val r x i (y i))

theorem payFour {U : Finset ι} (h : U.card=4) (r : ι → ℕ) :
    Pay (48 • once U) (AllFour r U) := by
  obtain ⟨a,b,c,d,hab,hac,had,hbc,hbd,hcd,rfl⟩ := card_eq_four.mp h
  have h1 := payQuad hab hac had hbc hbd hcd r
  have h2 := payQuad hac hab had hbc.symm hcd hbd r
  have h3 := payQuad had hab hac hbd.symm hcd.symm hbc r
  rw [show ({a,c,b,d} : Finset ι)={a,b,c,d} by ext;simp;tauto] at h2
  rw [show ({a,d,b,c} : Finset ι)={a,b,c,d} by ext;simp;tauto] at h3
  rw [show 48=16+16+16 by rfl]
  apply ((h1.pack h2).pack h3).mono
  rintro x ⟨⟨h1,h2⟩,h3⟩ y i j k l hij hik hil hjk hjl hkl he
  have hx {u} (hu : u ∈ ({i,j,k,l} : Finset ι)) : u=a ∨ u=b ∨ u=c ∨ u=d := by
    simpa only [he,mem_insert,mem_singleton] using hu
  have hi := hx (show i ∈ ({i,j,k,l} : Finset ι) by simp)
  have hj := hx (show j ∈ ({i,j,k,l} : Finset ι) by simp)
  have hk := hx (show k ∈ ({i,j,k,l} : Finset ι) by simp)
  have hl := hx (show l ∈ ({i,j,k,l} : Finset ι) by simp)
  specialize h1 (y a) (y b) (y c) (y d)
  specialize h2 (y a) (y c) (y b) (y d)
  specialize h3 (y a) (y d) (y b) (y c)
  clear he
  grind

lemma four_side {r : ι → ℕ} {x : ι → ℝ} {i j k l : ι}
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) (h : AllFour r {i,j,k,l} x) :
    CrossFour r x i j k l := by
  intro s t b d
  let y := fun u => if u=i then s else if u=j then t else if u=k then b else d
  simpa [y,hij.symm,hik.symm,hil.symm,hjk.symm,hjl.symm,hkl.symm] using
    h y i j k l hij hik hil hjk hjl hkl rfl

#print axioms payQuad
#print axioms payFour
#print axioms four_side
end
end JointGrid.Whole
