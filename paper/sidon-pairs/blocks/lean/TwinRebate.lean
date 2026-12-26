import TwinDiscount
namespace JointGrid.Whole
open Finset JointGrid.Rulers JointGrid.Multi
open scoped Classical
noncomputable section
set_option maxHeartbeats 2100000
variable {ι : Type*}

variable [Fintype ι]

def exceptPair (S : Finset ℕ) (r : ι → ℕ) (U : Finset ι) := S \ U.image r

def twoLess (V S : Finset ℕ) := 2*(duoPrice V ∅+(S.card-2))

def cheap (V S : Finset ℕ) : Index ι :=
  price 2 (twoLess V S) + price 3 (24*(V.card+2)) + price 4 48

def Partial (V S : Finset ℕ) (r : ι → ℕ) (x : ι → ℝ) :=
  ((∀ U ∈ powersetCard 2 univ, AllTwo r V (exceptPair S r U) U x) ∧
    (∀ U ∈ powersetCard 3 univ, AllThree V r U x)) ∧
      ∀ U ∈ powersetCard 4 univ, AllFour r U x

theorem pay_partial {V S : Finset ℕ} {r : ι → ℕ} (hr : ∀ i, r i ∈ S)
    (hi : Function.Injective r) : Pay (cheap V S) (Partial V S r) := by
  unfold cheap price Partial
  apply Pay.and
  · apply Pay.and
    · apply Pay.all
      intro U hU
      have he := (mem_powersetCard.mp hU).2
      have hh : (exceptPair S r U).card = S.card-2 := by
        have hu : U.image r ⊆ S := by
          intro x hx
          obtain ⟨i,_,rfl⟩ := mem_image.mp hx
          exact hr i
        rw [exceptPair,card_sdiff_of_subset hu,card_image_of_injective _ hi,he]
      have hw : twoLess V S = duoCost V (exceptPair S r U) := by
        simp only [twoLess,duoCost,duoPrice,card_empty,hh]
        omega
      rw [hw]
      exact payTwo _ _ _ he
    exact Pay.all _ fun _ h => payThree (mem_powersetCard.mp h).2 _ _
  exact Pay.all _ fun _ h => payFour (mem_powersetCard.mp h).2 _

theorem cheaper (V S : Finset ℕ) {r : ι → ℕ}
    (hr : ∀ i, r i ∈ S) (hi : Function.Injective r) (i : ι) :
    cheap V S i + 4*(Fintype.card ι-1) ≤ prices V S i := by
  have hs : Fintype.card ι ≤ S.card := by
    have hu : univ.image r ⊆ S := by
      intro x hx
      obtain ⟨j,_,rfl⟩ := mem_image.mp hx
      exact hr j
    simpa [card_image_of_injective _ hi] using card_le_card hu
  unfold cheap prices
  simp only [Finsupp.add_apply,price_eq _ 2 _ (by decide),show 2-1=(1:ℕ) by decide,
    Nat.choose_one_right]
  by_cases hm : Fintype.card ι ≤ 1
  · simp [show Fintype.card ι-1=0 by omega]
  have he : duoCost V S = twoLess V S+4 := by
    simp only [duoCost,duoPrice,twoLess,card_empty]
    omega
  rw [he]
  exact le_of_eq (by ring)

theorem restore {V S : Finset ℕ} {r f : ι → ℕ} {x : ι → ℝ}
    (hx : ∀ i, x i = f i) (hl : ∀ i, f i ≤ r i) (h : Partial V S r x) : ClearBlock V S r x := by
  refine ⟨⟨?_,h.1.2⟩,h.2⟩
  intro U hU i j hij hp s t
  have hh := h.1.1 U hU i j hij hp
  have hg := hh s t
  refine {hg with target := ?_}
  intro a ha he
  by_cases hw : a ∈ U.image r
  · obtain ⟨k,hk,rfl⟩ := mem_image.mp hw
    rw [←hp,mem_insert,mem_singleton] at hk
    have hv (p : ι) (q : Bool) := val_nat (hl p) (hx p) q
    rw [hv,hv] at he
    have e : pt r f i s + pt r f j t = r k := by exact_mod_cast he
    rcases hk with rfl|rfl
    · have hu := pt_sum (hl k) s
      exact ((hh (!s) t).clear _ _ (hv _ _) (hv _ _)).ne (by omega)
    have hu := pt_sum (hl k) t
    exact ((hh s (!t)).clear _ _ (hv _ _) (hv _ _)).ne (by omega)
  exact hg.target _ (mem_sdiff.mpr ⟨ha,hw⟩) he

#print axioms pay_partial
#print axioms cheaper
#print axioms restore
end
end JointGrid.Whole
