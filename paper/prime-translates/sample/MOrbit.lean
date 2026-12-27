import LocalObstruction

open Finset Real PrimePairSieve PrimePairSieve.Banks PrimePairSieve.PrimeBank
open scoped Classical
noncomputable section
namespace Pool

structure Shell (d : ℕ) (S : Finset ℕ) : Prop where
  nonempty : S.Nonempty
  small : ∀ a ∈ S, a < d
  even : ∀ a ∈ S, Even a
  stable : ∀ p, Nat.Coprime p d → ∀ a ∈ S, (p*a) % d ∈ S

def compatible (d : ℕ) (S : Finset ℕ) (p : ℕ) :=
  S.filter (fun a => ∀ r : ℕ, r.Prime → r ∣ d → ¬ p ≡ a [MOD r])

def rows (X d : ℕ) (S : Finset ℕ) := S.biUnion (slice X d)

variable {X d p : ℕ} {S T : Finset ℕ}

lemma Shell.pos (h : Shell d S) : 0 < d := by
  obtain ⟨a,ha⟩ := h.nonempty
  exact Nat.zero_lt_of_lt (h.small a ha)

lemma Shell.cost (h : Shell d S) (hp : p.Coprime d) :
    (compatible d S p).card ≤ (compatible d S 1).card := by
  let f := fun a => (p*a) % d
  have hi : Set.InjOn f (S : Set ℕ) := by
    intro a ha b hb hab
    have he : a ≡ b [MOD d] := Nat.ModEq.cancel_left_of_coprime hp.symm hab
    rwa [Nat.ModEq,Nat.mod_eq_of_lt (h.small a ha),Nat.mod_eq_of_lt (h.small b hb)] at he
  have he : S.image f = S :=
    eq_of_subset_of_card_le (image_subset_iff.mpr (h.stable p hp)) (card_image_of_injOn hi).ge
  apply le_trans _ (card_image_le (f:=f) (s:=compatible d S 1))
  apply card_le_card
  intro a ha
  obtain ⟨hs,hc⟩ := mem_filter.mp ha
  obtain ⟨b,hb,rfl⟩ := mem_image.mp (show a ∈ S.image f by rwa [he])
  refine mem_image.mpr ⟨b,mem_filter.mpr ⟨hb,?_⟩,rfl⟩
  intro r hr hd h1
  apply hc r hr hd
  exact (show p ≡ p*b [MOD r] by simpa only [mul_one] using h1.mul_left p).trans
    (((Nat.mod_modEq (p*b) d).of_dvd hd).symm)

lemma Shell.mem (h : Shell d S) {n : ℕ} :
    n ∈ rows X d S ↔ n ∈ Ioc (2*X) (3*X) ∧ n % d ∈ S := by
  constructor
  · intro hn
    obtain ⟨a,ha,hn⟩ := mem_biUnion.mp hn
    obtain ⟨hi,he⟩ := mem_filter.mp hn
    rw [Nat.ModEq,Nat.mod_eq_of_lt (h.small a ha)] at he
    exact ⟨hi,he.symm ▸ ha⟩
  · rintro ⟨hi,ha⟩
    exact mem_biUnion.mpr ⟨_,ha,mem_filter.mpr ⟨hi,(Nat.mod_modEq _ _).symm⟩⟩

lemma Shell.sub (h : Shell d S) (hd : Even d) : rows X d S ⊆ targets X := by
  intro n hn
  obtain ⟨hi,ha⟩ := h.mem.mp hn
  have ht : 2 ∣ n := ((Nat.mod_modEq n d).dvd_iff (even_iff_two_dvd.mp hd)).mp
    (even_iff_two_dvd.mp (h.even _ ha))
  exact mem_filter.mpr ⟨hi,even_iff_two_dvd.mpr ht⟩

lemma Shell.size (h : Shell d S) (X : ℕ) :
    (S.card:ℝ) * ((X:ℝ)/d - 1) ≤ (rows X d S).card := by
  have hd : Set.PairwiseDisjoint (S : Set ℕ) (slice X d) := by
    intro a ha b hb hne
    rw [Function.onFun,disjoint_left]
    intro n hn hn'
    have he := (mem_filter.mp hn).2.symm.trans (mem_filter.mp hn').2
    rw [Nat.ModEq,Nat.mod_eq_of_lt (h.small a ha),Nat.mod_eq_of_lt (h.small b hb)] at he
    exact hne he
  rw [rows,card_biUnion hd,Nat.cast_sum,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum (fun a ha => by linarith only [slice_size (X:=X) (h.small a ha)])

end Pool
