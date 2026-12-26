import ThreeFour
namespace JointGrid.Multi
open Finset MvPolynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {ι : Type*}

def trio (T : Finset ℕ) (f : ℕ → ℝ) (z : ι → ℝ) (i j k : ι) :=
  z i + z j ≠ z k + z k ∧ ∀ u ∈ T, z i + z j ≠ z k + f u

def triples (U : Finset ι) (T : Finset ℕ) (f : ℕ → ℝ) (z : ι → ℝ) :=
  ∀ i j k : ι, i ≠ j → i ≠ k → j ≠ k → ({i,j,k} : Finset ι)=U → trio T f z i j k

lemma trio_pay {i j k : ι} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (T : Finset ℕ) (f : ℕ → ℝ) (s : ι → ℝ) :
    Pay ((T.card+1) • once {i,j,k}) (fun x => trio T f (x-s) i j k) := by
  have old := Pay.all (p:=fun _ => once {i,j,k})
    (A:=fun u (x : ι → ℝ) => x i+x j ≠ 1*x k+(s i+s j-s k+f u)) T
    (fun u _ => Pay.three hij hik hjk 1 _)
  rw [sum_const] at old
  have ht := old.and (Pay.three hij hik hjk 2 (s i+s j-s k-s k))
  rw [← succ_nsmul] at ht
  apply ht.mono
  rintro x ⟨h,h'⟩
  constructor
  · intro he
    simp only [Pi.sub_apply] at he
    apply h'
    linarith
  intro u hu he
  simp only [Pi.sub_apply] at he
  apply h u hu
  linarith

theorem three_pay {U : Finset ι} (h : U.card=3)
    (T : Finset ℕ) (f : ℕ → ℝ) (s : ι → ℝ) :
    Pay ((3*(T.card+1)) • once U) (fun x => triples U T f (x-s)) := by
  obtain ⟨a,b,c,hab,hac,hbc,rfl⟩ := card_eq_three.mp h
  have h1 := trio_pay hab hac hbc T f s
  have h2 := trio_pay hac hab hbc.symm T f s
  have h3 := trio_pay hbc hab.symm hac.symm T f s
  rw [show ({a,c,b} : Finset ι)={a,b,c} by ext;simp;tauto] at h2
  rw [show ({b,c,a} : Finset ι)={a,b,c} by ext;simp;tauto] at h3
  rw [show 3*(T.card+1)=T.card+1+(T.card+1)+(T.card+1) by omega]
  apply ((h1.pack h2).pack h3).mono
  rintro x ⟨⟨h1,h2⟩,h3⟩ i j k hij hik hjk he
  have hx {u} (hu : u ∈ ({i,j,k} : Finset ι)) : u=a ∨ u=b ∨ u=c := by
    simpa only [he,mem_insert,mem_singleton] using hu
  have hi := hx (show i ∈ ({i,j,k} : Finset ι) by simp)
  have hj := hx (show j ∈ ({i,j,k} : Finset ι) by simp)
  have hk := hx (show k ∈ ({i,j,k} : Finset ι) by simp)
  have rev {u v w} (hp : trio T f (x-s) u v w) : trio T f (x-s) v u w := by
    unfold trio at *
    rwa [add_comm ((x-s) v)]
  have ha := rev h1
  have hb := rev h2
  have hc := rev h3
  grind

#print axioms trio_pay
#print axioms three_pay
end
end JointGrid.Multi
