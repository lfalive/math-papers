import PrivateLandscape
import PrivateMixed
import PrivateTrials

namespace RecurrentBasis.Wide

open Finset Cube
open scoped Classical

variable {A : Set ℕ} {M n t x y z j p : ℕ} {h q : ℕ → ℕ} {b : ℕ → Bool}

def neigh (h q : ℕ → ℕ) (n a : ℕ) : Finset ℕ :=
  zone (((allStages h q n).erase n) ∩ pairStages h q a) a

def test (h q : ℕ → ℕ) (n x : ℕ) : Trial where
  support := neigh h q n x ∪ neigh h q n (n-x)
  target := fun z => decide (z=x ∨ z=n-x)

lemma forward (hz : z ∈ neigh h q n x) : x ∈ zone (allStages h q n) z := by
  apply sym_zone
  rw [neigh,mem_zone] at hz
  rw [mem_zone]
  exact hz.imp_right fun hh => (mem_erase.mp (mem_inter.mp hh).1).2

lemma test_correct (hb : hit (test h q n x) b)
    (hz : z ∈ (test h q n x).support) : b z = true ↔ z = x ∨ z = n-x := by
  rw [hb z hz]
  exact decide_eq_true_iff

namespace Schedule

variable (hs : Schedule A M h q)
include hs

lemma guarantee (ha : x ∈ A) (hf : Forced M q x) : x ∈ chosen A M h q b := by
  refine keep_iff.mpr ⟨⟨ha,Or.inl hf,hs.unblocked hf⟩,?_⟩
  intro y hy hy' ht hn
  exact ((hy'.2.2) (hs.shield hf hy ht hn)).elim

lemma keyChosen (hj : M+10 ≤ j) : q j ∈ chosen A M h q b :=
  hs.guarantee (hs.key _ hj).mem (.inr ⟨j,hj,rfl⟩)

lemma prefixSum (ht : t ≤ M) (ha : Sum A t) : Sum (chosen A M h q b) t := by
  obtain ⟨x,hx,y,hy,rfl⟩ := ha
  exact ⟨x,hs.guarantee hx (.inl (by omega)),y,hs.guarantee hy (.inl (by omega)),rfl⟩

lemma activeSum (ht : Target M h q t) (hp : owner q t ∈ chosen A M h q b) :
    Sum (chosen A M h q b) t :=
  ⟨_,hs.keyChosen ht.1,_,hp,(hs.targetInfo ht).2.2.2.1⟩

lemma sorted (ht : Target M h q (x+y)) (hp : owner q (x+y) ∈ chosen A M h q b)
    (hx : x ∈ chosen A M h q b) (hy : y ∈ chosen A M h q b) (hl : y ≤ x) :
    y = owner q (x+y) := by
  obtain ⟨_,_,hf,he,_⟩ := hs.targetInfo ht
  by_contra hn
  exact (keep_iff.mp hx).2 y hl (keep_iff.mp hy).1 ht (by omega) (by omega) hp

lemma sole (ht : Target M h q t) (hp : owner q t ∈ chosen A M h q b) :
    Only (chosen A M h q b) (owner q t) t := by
  rintro x hx y hy rfl
  rcases le_total y x with hxy|hxy
  · exact Or.inr (hs.sorted ht hp hx hy hxy)
  rw [add_comm x y] at ht hp ⊢
  exact Or.inl (hs.sorted ht hp hy hx hxy)

lemma individual (hj : M+10 ≤ j) (hp : 0 < p) (hp' : p ≤ h j)
    (hb : p ∈ chosen A M h q b) :
    p < q j ∧ 2^j < p+q j ∧ p+q j < 2^(j+1) ∧ Only (chosen A M h q b) p (p+q j) := by
  obtain ⟨ht,_,he,hl,hu,hpq⟩ := hs.scheduled hj hp hp'
  rw [add_comm p (q j)]
  refine ⟨hpq,hl,hu,?_⟩
  have hh := hs.sole (b := b) ht (by rwa [he])
  rwa [he] at hh

lemma neigh_small (hx : x ≤ n) : (neigh h q n x).card ≤ 2*tall h n + 1 :=
  (zone_count _ _).trans (Nat.add_le_add_right
    ((card_le_card inter_subset_right).trans (hs.pair_count hx)) _)

lemma size (hx : x ∈ pool A h q n) : (test h q n x).support.card ≤ width (tall h n) := by
  have hh := (clear_ends hx).2.2.1
  apply (card_union_le _ _).trans
  apply (Nat.add_le_add (hs.neigh_small hh) (hs.neigh_small (Nat.sub_le n x))).trans
  unfold width
  omega

lemma freq (n z : ℕ) :
    ((pool A h q n).filter fun x => z ∈ (test h q n x).support).card ≤
      width (tall h n)*(band n+6) := by
  let Z := zone (allStages h q n) z
  have hz : Z.card ≤ (band n+6)*tall h n + 1 :=
    (zone_count _ _).trans (Nat.add_le_add_right hs.all_count _)
  have sub : (pool A h q n).filter (fun x => z ∈ (test h q n x).support) ⊆
      Z ∪ Z.image (fun y => n-y) := by
    intro x hx
    obtain ⟨hp,ht⟩ := mem_filter.mp hx
    rcases mem_union.mp ht with ha|ha
    · exact mem_union.mpr (.inl (forward ha))
    have hle := (clear_ends hp).2.2.1
    exact mem_union.mpr (.inr (mem_image.mpr ⟨_,forward ha,by omega⟩))
  apply (card_le_card sub).trans
  apply (card_union_le _ _).trans
  apply (Nat.add_le_add hz (card_image_le.trans hz)).trans
  unfold width
  rw [add_mul 2 (12*_),mul_assoc 12,mul_comm (tall h n)]
  omega

lemma enough (hn : M ≤ n) (he : Even n) :
    let D := width (tall h n)
    ∃ I ⊆ pool A h q n, Local I (test h q n) D ∧ D^2*2^D*(2*(band n+3)) ≤ I.card := by
  apply uneven _ _ (fun _ hx => hs.size hx) (hs.freq n) _ (hs.cost hn he)
  · unfold width
    omega
  · intro x _
    exact ⟨x,mem_union.mpr (.inl (mem_insert_self _ _))⟩
  exact Nat.mul_pos (by unfold width; omega) (by omega)

noncomputable def options (hs : Schedule A M h q) (n : ℕ) :=
  if hn : M ≤ n ∧ Even n then (hs.enough hn.1 hn.2).choose else ∅

lemma options_ok (hn : M ≤ n ∧ Even n) :
    let D := width (tall h n)
    hs.options n ⊆ pool A h q n ∧ Local (hs.options n) (test h q n) D ∧
      D^2*2^D*(2*(band n+3)) ≤ (hs.options n).card := by
  unfold options
  rw [dite_eq_left hn]
  exact (hs.enough hn.1 hn.2).choose_spec

noncomputable def plan (hs : Schedule A M h q) : Plan where
  need := fun n => M ≤ n ∧ Even n
  pool := hs.options
  trial := test h q
  width := fun n => width (tall h n)
  localBound := fun _ hn => (hs.options_ok hn).2.1
  plenty := fun _ hn => (hs.options_ok hn).2.2

lemma keepEnd (ha : x ∈ A) (hu : x ≤ n) (hm : x ∉ trim h q n)
    (hb : ∀ y ∈ neigh h q n x, b y = true ↔ y=x ∨ x+y=n)
    (hi : Target M h q n → owner q n ∉ chosen A M h q b) : x ∈ chosen A M h q b := by
  have bx := (hb x (mem_insert_self _ _)).mpr (.inl rfl)
  refine keep_iff.mpr ⟨⟨ha,.inr bx,hs.free hu hm⟩,?_⟩
  intro y hy ht htar _ _ hp
  by_cases he : x+y=n
  · rw [he] at htar hp
    exact hi htar hp
  have hu' : x+y ≤ 32*n := by omega
  have hm' := globalTarget htar hu'
  have hy' := ht.2.1.resolve_left (hs.no_fixed hm htar hu')
  have hz : y ∈ neigh h q n x := mem_zone.mpr
    (.inr (mem_inter.mpr ⟨mem_erase.mpr ⟨he,hm'⟩,localTarget htar hy⟩))
  have he' := ((hb y hz).mp hy').resolve_right he
  apply hm
  rw [trim,mem_biUnion]
  exact ⟨x+y,hm',mem_insert.mpr (.inl (by omega))⟩

lemma hitSum (hx : x ∈ pool A h q n) (hb : hit (test h q n x) b)
    (hi : Target M h q n → owner q n ∉ chosen A M h q b) : Sum (chosen A M h q b) n := by
  obtain ⟨ha,hc,hx',hm,hm'⟩ := clear_ends hx
  refine ⟨x,hs.keepEnd ha hx' hm ?_ hi,n-x,
    hs.keepEnd hc (by omega) hm' ?_ hi,by omega⟩
  · intro y hy
    rw [test_correct hb (mem_union.mpr (.inl hy))]
    omega
  intro y hy
  rw [test_correct hb (mem_union.mpr (.inr hy))]
  omega

lemma represent (hb : ∀ n, hs.plan.win n b) (hn : M ≤ n) (he : Even n) :
    Sum (chosen A M h q b) n := by
  by_cases htar : Target M h q n ∧ owner q n ∈ chosen A M h q b
  · exact hs.activeSum htar.1 htar.2
  obtain ⟨x,hx,hb'⟩ := hb n ⟨hn,he⟩
  exact hs.hitSum ((hs.options_ok ⟨hn,he⟩).1 hx) hb' (fun ht hp => htar ⟨ht,hp⟩)

end Schedule

end RecurrentBasis.Wide
