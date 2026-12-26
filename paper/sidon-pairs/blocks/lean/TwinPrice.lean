import TwinTwo
import TwinThree
import TwinFour
namespace JointGrid.Whole
open Finset JointGrid.Rulers JointGrid.Multi
open scoped Classical
noncomputable section
set_option maxHeartbeats 2100000
variable {ι : Type*}

variable [Fintype ι]

def price (n d : ℕ) : Index ι := ∑ U ∈ powersetCard n (univ : Finset ι), d • once U

lemma price_eq (i : ι) (n d : ℕ) (h : 1 ≤ n) :
    price n d i = (Fintype.card ι - 1).choose (n-1) * d := by
  have he : ((powersetCard n (univ : Finset ι)).filter fun U => i ∈ U).card =
      (Fintype.card ι - 1).choose (n-1) := by
    simpa using card_filter_powersetCard_subset {i} univ n (subset_univ _) (by simpa using h)
  unfold price
  rw [←he,←smul_eq_mul,←sum_const,sum_filter]
  simp [once_at]

def prices (V S : Finset ℕ) : Index ι :=
  price 2 (duoCost V S) + price 3 (24*(V.card+2)) + price 4 48

def more (h e n : ℕ) :=
  h*(cost e+2*n+4*e+6) + h.choose 2*(24*(e+2)) + h.choose 3*48

theorem prices_le (V S : Finset ℕ) (i : ι) :
    prices V S i ≤ more (Fintype.card ι-1) V.card S.card := by
  unfold prices more
  simp only [Finsupp.add_apply,price_eq _ 2 _ (by decide),price_eq _ 3 _ (by decide),
    price_eq _ 4 _ (by decide)]
  apply Nat.add_le_add (Nat.add_le_add _ le_rfl) le_rfl
  simpa only [show 2-1=(1:ℕ) by decide,Nat.choose_one_right] using
    Nat.mul_le_mul_left (Fintype.card ι-1) (duo_bound V S)

def ClearBlock (V S : Finset ℕ) (r : ι → ℕ) (x : ι → ℝ) :=
  ((∀ U ∈ powersetCard 2 univ, AllTwo r V S U x) ∧
    (∀ U ∈ powersetCard 3 univ, AllThree V r U x)) ∧
      ∀ U ∈ powersetCard 4 univ, AllFour r U x

theorem payBlock (V S : Finset ℕ) (r : ι → ℕ) :
    Pay (prices V S) (ClearBlock V S r) := by
  unfold prices price ClearBlock
  apply Pay.and
  · apply Pay.and
    · exact Pay.all _ fun _ h => payTwo _ _ _ (mem_powersetCard.mp h).2
    exact Pay.all _ fun _ h => payThree (mem_powersetCard.mp h).2 _ _
  exact Pay.all _ fun _ h => payFour (mem_powersetCard.mp h).2 _

variable {V S : Finset ℕ} {r : ι → ℕ} {x : ι → ℝ} {i j k l : ι}

lemma ClearBlock.two (h : ClearBlock V S r x) (hij : i ≠ j) (s t : Bool) :
    Duo V S (r i) (r j) (val r x i s) (val r x j t) :=
  h.1.1 {i,j} (mem_powersetCard.mpr ⟨subset_univ _,by simp [hij]⟩) i j hij rfl s t

lemma ClearBlock.three (h : ClearBlock V S r x) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    AllSides V r i j k x :=
  h.1.2 {i,j,k} (mem_powersetCard.mpr ⟨subset_univ _,by simp [hij,hik,hjk]⟩)
    i j k hij hik hjk rfl

lemma ClearBlock.four (h : ClearBlock V S r x) (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) : CrossFour r x i j k l :=
  four_side hij hik hil hjk hjl hkl (h.2 {i,j,k,l}
    (mem_powersetCard.mpr ⟨subset_univ _,by simp [hij,hik,hil,hjk,hjl,hkl]⟩))

#print axioms payBlock
#print axioms prices_le
end
end JointGrid.Whole
