import TwinOptimal
namespace JointGrid.Whole
open Finset JointGrid.Rulers JointGrid.Multi
open scoped Classical
noncomputable section
set_option maxHeartbeats 2100000
variable {ι : Type*}

namespace Integral

def Ends (f : ℤ → ℤ) (S : Finset ℤ) :=
  S.image f ∪ S.image (fun i => i-f i)

def Selected (L : ℤ → Finset ℤ) (S : Finset ℤ) :=
  ∃ f : ℤ → ℤ, (∀ i ∈ S, f i ∈ L i) ∧ (Ends f S).card=2*S.card ∧
    ∀ a ∈ Ends f S, ∀ b ∈ Ends f S, ∀ c ∈ Ends f S, ∀ d ∈ Ends f S, a+b=c+d → a=c ∨ a=d

def Width (L : ℤ → Finset ℤ) (S : Finset ℤ) :=
  ∑ i ∈ S, (i.natAbs + ∑ z ∈ L i, (z.natAbs+(i-z).natAbs))

variable {L : ℤ → Finset ℤ} {S : Finset ℤ}

def shift (m : ℕ) (i : ℤ) := (i+2*m).toNat
def encode (m : ℕ) (z : ℤ) := (z+m).toNat
def decode (m : ℕ) (j : ℕ) := (j:ℤ)-m
def lists (m : ℕ) (L : ℤ → Finset ℤ) (j : ℕ) :=
  (L ((j:ℤ)-2*m)).image (encode m)

structure Wide (m : ℕ) (L : ℤ → Finset ℤ) (S : Finset ℤ) : Prop where
  sums : ∀ i ∈ S, 0 ≤ i + 2*m
  entry : ∀ i ∈ S, ∀ x ∈ L i, 0 ≤ x + m ∧ 0 ≤ i-x + m

lemma enough_space (L : ℤ → Finset ℤ) (S : Finset ℤ) : Wide (Width L S) L S := by
  have h (i) (hi : i ∈ S) : i.natAbs + (∑ z ∈ L i, (z.natAbs+(i-z).natAbs)) ≤ Width L S :=
    single_le_sum (f:=fun a : ℤ => a.natAbs + ∑ z ∈ L a, (z.natAbs+(a-z).natAbs))
      (fun _ _ => Nat.zero_le _) hi
  constructor
  · intro i hi
    have := h i hi
    omega
  intro i hi x hx
  have h0 := h i hi
  have h1 : x.natAbs+(i-x).natAbs ≤ ∑ z ∈ L i, (z.natAbs+(i-z).natAbs) :=
    single_le_sum (f:=fun z : ℤ => z.natAbs+(i-z).natAbs) (fun _ _ => Nat.zero_le _) hx
  omega

variable {m : ℕ}
lemma back (hw : Wide m L S) {i : ℤ} (hi : i ∈ S) :
    (shift m i : ℤ)-2*m=i := by
  have := hw.sums i hi
  unfold shift
  omega

lemma shifted_lists (hw : Wide m L S) {i : ℤ} (hi : i ∈ S) :
    lists m L (shift m i) = (L i).image (encode m) := by
  rw [lists,back hw hi]

lemma shift_card (hw : Wide m L S) : (S.image (shift m)).card=S.card := by
  apply card_image_of_injOn
  intro i hi j hj he
  exact (back hw hi).symm.trans (by rw [he, back hw hj])

lemma list_card (hw : Wide m L S) {i : ℤ} (hi : i ∈ S) :
    (lists m L (shift m i)).card=(L i).card := by
  rw [shifted_lists hw hi]
  apply card_image_of_injOn
  intro x hx y hy he
  have h1 := hw.entry _ hi _ hx
  have h2 := hw.entry _ hi _ hy
  unfold encode at he
  omega

lemma list_sound (hw : Wide m L S) : Sound (lists m L) (S.image (shift m)) := by
  intro j hj u hu
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
  rw [shifted_lists hw hi] at hu
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
  have h := hw.entry _ hi _ hx
  have ht := hw.sums _ hi
  unfold encode shift
  omega

#print axioms list_sound
#print axioms list_card
end Integral
end
end JointGrid.Whole
