import PrivateWindow
import PrivateSelection
import PrivateChoice

namespace RecurrentBasis

open Finset Cube

def zone (S : Finset ℕ) (x : ℕ) :=
  insert x ((S.filter fun t => x ≤ t).image fun t => t-x)

def others (M : ℕ) (h q : ℕ → ℕ) (n : ℕ) := (aims M h q n).erase n

def test (M : ℕ) (h q : ℕ → ℕ) (n x : ℕ) : Trial where
  support := zone (others M h q n) x ∪ zone (others M h q n) (n-x)
  target := fun z => decide (z = x ∨ z = n-x)

variable {A : Set ℕ} {M n t x y z : ℕ} {h q : ℕ → ℕ} {b : ℕ → Bool}

lemma mem_zone {S : Finset ℕ} : y ∈ zone S x ↔ y = x ∨ x+y ∈ S := by
  rw [zone,mem_insert,mem_image]
  constructor
  · rintro (he|⟨t,ht,he⟩)
    · exact .inl he
    obtain ⟨hs,hl⟩ := mem_filter.mp ht
    right
    rwa [show x+y=t by omega]
  rintro (he|hs)
  · exact .inl he
  exact .inr ⟨x+y,mem_filter.mpr ⟨hs,by omega⟩,by omega⟩

lemma sym_zone {S : Finset ℕ} (hy : y ∈ zone S x) : x ∈ zone S y := by
  rw [mem_zone] at *
  rw [add_comm y x,eq_comm]
  exact hy

lemma zone_count (S : Finset ℕ) (x : ℕ) : (zone S x).card ≤ S.card+1 := by
  apply (card_insert_le _ _).trans
  exact Nat.add_le_add_right (card_image_le.trans (card_le_card (filter_subset _ _))) _

lemma test_correct (hb : hit (test M h q n x) b)
    (hz : z ∈ (test M h q n x).support) : b z = true ↔ z = x ∨ z = n-x := by
  rw [hb z hz]
  exact decide_eq_true_iff

namespace Schedule
variable (hs : Schedule A M h q)
include hs

lemma zone_small : (zone (others M h q n) z).card ≤ 6*cap h n + 1 :=
  (zone_count _ _).trans (Nat.add_le_add_right
    ((card_le_card (erase_subset _ _)).trans hs.aim_count) _)

lemma localBound (n : ℕ) : Local (pool A M h q n) (test M h q n) (width (cap h n)) := by
  refine ⟨by unfold width; omega,?_,?_,?_⟩
  · intro x _
    exact ⟨x,mem_union.mpr (.inl (mem_insert_self _ _))⟩
  · intro x _
    apply (card_union_le _ _).trans
    apply (Nat.add_le_add hs.zone_small hs.zone_small).trans
    unfold width
    omega
  intro z
  let Z := zone (others M h q n) z
  have sub : (pool A M h q n).filter (fun x => z ∈ (test M h q n x).support) ⊆
      Z ∪ Z.image (fun y => n-y) := by
    intro x hx
    obtain ⟨hp,ht⟩ := mem_filter.mp hx
    rcases mem_union.mp ht with hz|hz
    · exact mem_union.mpr (.inl (sym_zone hz))
    have hle := (clear_ends hp).2.2.1
    exact mem_union.mpr (.inr (mem_image.mpr ⟨_,sym_zone hz,by omega⟩))
  apply (card_le_card sub).trans
  apply (card_union_le _ _).trans
  apply (Nat.add_le_add hs.zone_small (card_image_le.trans hs.zone_small)).trans
  unfold width
  omega

noncomputable def plan (hs : Schedule A M h q) : Plan where
  need := fun n => M ≤ n ∧ Even n
  pool := pool A M h q
  trial := test M h q
  width := fun n => width (cap h n)
  localBound := fun n _ => hs.localBound n
  plenty := fun _ hn => hs.plenty hn.1 hn.2

lemma keepEnd (hn : 0 < n)
    (ha : x ∈ A) (hl : n ≤ 4*x) (hu : x ≤ n) (hm : x ∉ marked M h q n)
    (hb : ∀ y ∈ zone (others M h q n) x, b y = true ↔ y=x ∨ x+y=n)
    (hi : Target M h q n → owner q n ∉ chosen A M h q b) : x ∈ chosen A M h q b := by
  have bx := (hb x (mem_insert_self _ _)).mpr (.inl rfl)
  refine keep_iff.mpr ⟨⟨ha,.inr bx,hs.off_mark hn hl hu hm⟩,?_⟩
  intro y hy ht htar _ _ hp
  by_cases he : x+y=n
  · rw [he] at htar hp
    exact hi htar hp
  have hu' : x+y ≤ 8*n := by omega
  have hm' := aimed hn htar (by omega) hu'
  have hy' := ht.2.1.resolve_left (hs.no_reserve hn hl hm htar hu')
  have hz : y ∈ zone (others M h q n) x :=
    mem_zone.mpr (.inr (mem_erase.mpr ⟨he,hm'⟩))
  have he' := ((hb y hz).mp hy').resolve_right he
  apply hm
  rw [marked,mem_biUnion]
  exact ⟨x+y,hm',mem_insert.mpr (.inl (by omega))⟩

lemma hitSum (hn : 0 < n) (hx : x ∈ pool A M h q n) (hb : hit (test M h q n x) b)
    (hi : Target M h q n → owner q n ∉ chosen A M h q b) : Sum (chosen A M h q b) n := by
  obtain ⟨ha,hc,hx',hl,hl',hm,hm'⟩ := clear_ends hx
  refine ⟨x,hs.keepEnd hn ha hl hx' hm ?_ hi,n-x,
    hs.keepEnd hn hc hl' (by omega) hm' ?_ hi,by omega⟩
  · intro y hy
    rw [test_correct hb (mem_union.mpr (.inl hy))]
    omega
  intro y hy
  rw [test_correct hb (mem_union.mpr (.inr hy))]
  omega

lemma represent (hb : ∀ n, hs.plan.win n b) (hn : M ≤ n) (he : Even n) :
    Sum (chosen A M h q b) n := by
  by_cases h : Target M h q n ∧ owner q n ∈ chosen A M h q b
  · exact hs.activeSum h.1 h.2
  have ht := hs.base
  obtain ⟨x,hx,hb'⟩ := hb n ⟨hn,he⟩
  exact hs.hitSum (by omega) hx hb' (fun htar hp => h ⟨htar,hp⟩)

end Schedule

end RecurrentBasis
