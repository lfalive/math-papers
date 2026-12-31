import ColourPack
import Plan16
import Plan17
import Plan18
import Plan19

namespace FiveColours
open Finset

def Solution (k : ℕ) (S : Finset ℕ) :=
  ∃ f g : ℕ → ℕ, (∀ n ∈ S, ValidPair k n (f n) (g n)) ∧
    let V := S.image f ∪ S.image g
    V.card = 2*S.card ∧ SidSet V

theorem complete {k : ℕ} (hk : 16 ≤ k) (hu : k < 20) : Complete k := by
  rcases show k=16 ∨ k=17 ∨ k=18 ∨ k=19 by omega with rfl|rfl|rfl|rfl
  · exact complete16
  · exact complete17
  · exact complete18
  exact complete19

lemma exact_size {k : ℕ} (hk : 16 ≤ k) (hu : k < 20)
    {S : Finset ℕ} (hs : ∀ a ∈ S, Row k a) (hc : S.card = size k) :
    Solution k S := by
  obtain ⟨F,hF,P,b,hc',hv,hb⟩ := complete hk hu S.toList
    (by simpa using hc) S.nodup_toList
  have hall : ∀ n ∈ F, Row k n := fun n hn => hs n (mem_toList.mp (hF.mem_iff.mp hn))
  have hnd := hF.nodup_iff.mpr S.nodup_toList
  have hinit : Consistent [] F := by simp [Consistent,Sid,Keep]
  obtain ⟨f,g,hfg,hV⟩ := pack hk hu hall hnd hinit hc' hv hb
  have he : F.toFinset = S := by ext n; rw [List.mem_toFinset,hF.mem_iff,mem_toList]
  have hl : F.length = S.card := by rw [hF.length_eq,length_toList]
  refine ⟨f,g,fun n hn => hfg n (hF.mem_iff.mpr (mem_toList.mpr hn)),?_⟩
  simpa only [he,hl,List.toFinset_nil,union_empty,List.length_nil,Nat.add_zero] using hV

lemma restrict {k : ℕ} {S T : Finset ℕ} (hs : S ⊆ T) (h : Solution k T) :
    Solution k S := by
  obtain ⟨f,g,hfg,hV⟩ := h
  let U := fun A : Finset ℕ => A.image f ∪ A.image g
  change (U T).card = 2*T.card ∧ SidSet (U T) at hV
  have hU : U S ⊆ U T := union_subset_union (image_mono f hs) (image_mono g hs)
  have hspl : U T ⊆ U S ∪ U (T \ S) := by
    have hg (u : ℕ → ℕ) : T.image u ⊆ S.image u ∪ (T \ S).image u := by
      intro x hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      by_cases he : y ∈ S
      · exact mem_union_left _ (mem_image_of_mem u he)
      exact mem_union_right _ (mem_image_of_mem u (mem_sdiff.mpr ⟨hy,he⟩))
    intro a ha
    rcases mem_union.mp ha with h|h
    · have := mem_union.mp (hg f h)
      simp only [U,mem_union]
      tauto
    have := mem_union.mp (hg g h)
    simp only [U,mem_union]
    tauto
  have bound (A : Finset ℕ) : (U A).card ≤ 2*A.card := by
    exact (card_union_le _ _).trans ((Nat.add_le_add card_image_le card_image_le).trans_eq
      (two_mul A.card).symm)
  refine ⟨f,g,fun n hn => hfg n (hs hn),?_,?_⟩
  · change (U S).card = 2*S.card
    have hle := (card_le_card hspl).trans (card_union_le _ _)
    have := card_sdiff_add_card_eq_card hs
    have := bound S
    have := bound (T \ S)
    omega
  intro a ha b hb c hc d hd
  exact hV.2 a (hU ha) b (hU hb) c (hU hc) d (hU hd)

lemma extend {k : ℕ} (hk : 16 ≤ k) {S : Finset ℕ}
    (hs : ∀ a ∈ S, Row k a) (hc : S.card ≤ size k) :
    ∃ T : Finset ℕ, S ⊆ T ∧ (∀ a ∈ T, Row k a) ∧ T.card = size k := by
  let U := (range 10).image (fun i => 2^k+2*i)
  have hu : U.card = 10 := by
    rw [show U=(range 10).image (fun i => 2^k+2*i) from rfl,
      card_image_of_injective _ (by intro i j h;dsimp only at h;omega),card_range]
  have hs' : size k ≤ (S ∪ U).card := by
    have hv : size k ≤ 10 := by unfold size; split_ifs <;> decide
    exact hv.trans (hu ▸ card_le_card (subset_union_right (s₁:=S) (s₂:=U)))
  obtain ⟨T,hst,htu,hcard⟩ := exists_subsuperset_card_eq subset_union_left hc hs'
  refine ⟨T,hst,?_,hcard⟩
  intro a ha
  rcases mem_union.mp (htu ha) with h|h
  · exact hs a h
  obtain ⟨i,hi,rfl⟩ := mem_image.mp h
  have hi' := mem_range.mp hi
  have hb : 2^16 ≤ 2^k := Nat.pow_le_pow_right (by decide) hk
  have he : Even (2^k) := Even.pow_of_ne_zero (by decide : Even (2:ℕ)) (by omega)
  exact ⟨by omega,by omega,he.add (even_two_mul i)⟩

theorem first_bands :
    ∀ k : ℕ, 16 ≤ k → k < 20 →
      let N : ℕ := 2^k
      ∀ S : Finset ℕ, (∀ a ∈ S, N ≤ a ∧ a < 2*N ∧ Even a) → S.card ≤ size k →
        ∃ f g : ℕ → ℕ, (∀ a ∈ S, (f a).Prime ∧ (g a).Prime ∧ f a + g a = a ∧ 2*f a < N) ∧
          let U := S.image f ∪ S.image g
          U.card = 2*S.card ∧
            ∀ x ∈ U, ∀ y ∈ U, ∀ u ∈ U, ∀ v ∈ U, x+y = u+v →
              ((x=u ∧ y=v) ∨ (x=v ∧ y=u)) := by
  intro k hk hu N S hs hc
  obtain ⟨T,hst,ht,he⟩ := extend hk hs hc
  exact restrict hst (exact_size hk hu ht he)

#print axioms complete
#print axioms exact_size
#print axioms restrict
#print axioms extend
#print axioms first_bands
end FiveColours
