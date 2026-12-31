import WdGear

open Finset
namespace BinaryDictionary

def toggle (A : Finset ℕ) (i : ℕ) := if i ∈ A then A.erase i else insert i A

variable {M x y : ℕ} {A B : Finset ℕ}

theorem toggle_mem {j i : ℕ} (h : j≠i) : j∈toggle A i ↔ j∈A := by
  unfold toggle
  split <;> simp [h]

theorem toggle_sub (ha : A ⊆ range M) (hi : x<M) : toggle A x ⊆ range M := by
  unfold toggle
  split
  · exact Subset.trans (erase_subset _ _) ha
  · exact insert_subset (mem_range.mpr hi) ha

theorem changed (h : y/2=x/2) (hp : (x%2=0 ↔ y%2≠0)) :
    gear M (toggle A (x/2)) x = gear M A y := by
  have e : x/2∈toggle A (x/2) ↔ x/2∉A := by
    unfold toggle
    split <;> simp_all
  unfold gear
  simp only [h,e,hp,ne_eq,not_iff_not]

theorem find_swap (hm : 0<M) (hne : circuit M A ≠ range (2*M)) :
    ∃ x < 2*M, ∃ y < 2*M,
      x ∉ circuit M A ∧ y ∈ circuit M A ∧
      let B := toggle A (x/2)
      gear M B x = gear M A y ∧ gear M B y = gear M A x ∧
      ∀ z, z≠x → z≠y → gear M B z = gear M A z := by
  classical
  have hex : ∃ x, x<2*M ∧ x∉circuit M A := by
    by_contra! h
    exact hne (Subset.antisymm (circuit_sub hm) (fun z hz => h z (mem_range.mp hz)))
  let x := Nat.find hex
  obtain ⟨h1,h2⟩ := Nat.find_spec hex
  change x<2*M at h1
  change x∉circuit M A at h2
  have hx : 0<x := Nat.pos_of_ne_zero (fun h => h2 (h.symm ▸ origin hm))
  let y := if x%2=0 then x+1 else x-1
  have hy : y<2*M := by unfold y;split <;> omega
  have he : y/2=x/2 := by unfold y;split <;> omega
  have hp : x%2=0 ↔ y%2≠0 := by unfold y;split <;> omega
  have hc : x/2∈circuit M A := by
    by_contra hn
    exact Nat.find_min hex (m:=x/2) (show x/2<x by omega) ⟨by omega,hn⟩
  have hh : gear M A y=x/2 := by
    have hne : gear M A x≠x/2 := fun h => h2 ((stable h1).mp (by rwa [h]))
    unfold gear at *
    rw [he]
    by_cases h : x/2∈A <;> simp only [h,true_iff,false_iff] at * <;>
      split at hne <;> split <;> omega
  refine ⟨x,h1,y,hy,h2,(stable hy).mp (by rwa [hh]),changed he hp,?_,?_⟩
  · rw [←he]
    exact changed he.symm (by omega)
  · intro z hz ht
    have h : z/2≠x/2 := by omega
    unfold gear
    simp only [toggle_mem h]

theorem joined_aux (hx : x<2*M) (hsep : ¬(x∈circuit M A ↔ y∈circuit M A))
    (ho : ∀ z, z≠x → z≠y → gear M B z = gear M A z) :
    gear M A x ∈ circuit M B → x∈circuit M B := by
  obtain ⟨t,_,he⟩ := tour_back A hx
  suffices h : ∀ n z, z<2*M → (z∈circuit M A ↔ x∈circuit M A) →
      tour M A z n = x → z∈circuit M B → x∈circuit M B from
    h t _ (gear_range hx) (stable hx) he
  intro n
  induction n with
  | zero =>
    intro z _ _ hz hb
    change z=x at hz
    rwa [←hz]
  | succ n ih =>
    intro z hz hza ht hb
    by_cases h : z=x
    · rwa [←h]
    have h' : z≠y := fun hy => hsep (hy ▸ hza.symm)
    rw [tour_first] at ht
    exact ih _ (gear_range hz) ((stable hz).trans hza) ht
      (by rw [←ho z h h'];exact (stable hz).mpr hb)

theorem joined (hm : 0<M) (hx : x<2*M) (hy : y<2*M)
    (hn : x ∉ circuit M A) (hc : y ∈ circuit M A)
    (h1 : gear M B x = gear M A y) (h2 : gear M B y = gear M A x)
    (ho : ∀ z, z≠x → z≠y → gear M B z = gear M A z) :
    circuit M A ⊆ circuit M B ∧ ∀ t, tour M A x t ∈ circuit M B := by
  have he : x∈circuit M B ↔ y∈circuit M B := by
    constructor
    · intro hb
      exact joined_aux hy (fun h => hn (h.mp hc)) (fun z a b => ho z b a)
        (by rw [←h1];exact (stable hx).mpr hb)
    · intro hb
      exact joined_aux hx (fun h => hn (h.mpr hc)) ho
        (by rw [←h2];exact (stable hy).mpr hb)
  have step : ∀ z<2*M, z∈circuit M B → gear M A z∈circuit M B := by
    intro z hz hb
    by_cases h : z=x
    · subst z
      rw [←h2]
      exact (stable hy).mpr (he.mp hb)
    by_cases h' : z=y
    · subst z
      rw [←h1]
      exact (stable hx).mpr (he.mpr hb)
    rw [←ho z h h']
    exact (stable hz).mpr hb
  have path (z) (hz : z<2*M) (hb : z∈circuit M B) (t) :
      tour M A z t ∈ circuit M B := by
    induction t with
    | zero => exact hb
    | succ _ ih => exact step _ (tour_range hz) ih
  have hh : circuit M A ⊆ circuit M B := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    exact path _ (by omega) (origin hm) _
  exact ⟨hh,path x hx (he.mpr (hh hc))⟩

end BinaryDictionary

#print axioms BinaryDictionary.toggle_mem
#print axioms BinaryDictionary.toggle_sub
#print axioms BinaryDictionary.changed
#print axioms BinaryDictionary.find_swap
#print axioms BinaryDictionary.joined_aux
#print axioms BinaryDictionary.joined
