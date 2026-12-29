import RepairWindow

namespace RecurrentBasis.Repair

open Finset Cube
open scoped Classical

variable {A D : Set ℕ} {M n t x y z j p : ℕ} {h q : ℕ → ℕ} {b : ℕ → Bool}

def neigh (h q : ℕ → ℕ) (n a : ℕ) : Finset ℕ :=
  zone (((stages h q n).erase n) ∩ Wide.pairStages h q a) a

def test (h q : ℕ → ℕ) (n x : ℕ) : Trial where
  support := neigh h q n x ∪ neigh h q n (n-x)
  target := fun z => decide (z=x ∨ z=n-x)

lemma forward (hz : z ∈ neigh h q n x) : x ∈ zone (stages h q n) z := by
  apply sym_zone
  rw [neigh,mem_zone] at hz
  rw [mem_zone]
  exact hz.imp_right fun hh => (mem_erase.mp (mem_inter.mp hh).1).2

lemma test_correct (hb : hit (test h q n x) b)
    (hz : z ∈ (test h q n x).support) : b z = true ↔ z = x ∨ z = n-x := by
  rw [hb z hz]
  exact decide_eq_true_iff

namespace Schedule

variable (hs : Schedule A D M h q)
include hs

lemma neigh_small (hx : x ≤ n) : (neigh h q n x).card ≤ 2*tall h n + 1 :=
  (zone_count _ _).trans (Nat.add_le_add_right
    ((card_le_card inter_subset_right).trans (hs.pair_count hx)) _)

lemma size (hx : x ∈ pool A D h q n) : (test h q n x).support.card ≤ width (tall h n) := by
  have hh := (clear_ends hx).2.2.1
  apply (card_union_le _ _).trans
  apply (Nat.add_le_add (hs.neigh_small hh) (hs.neigh_small (Nat.sub_le n x))).trans
  unfold width
  omega

lemma freq (n z : ℕ) :
    ((pool A D h q n).filter fun x => z ∈ (test h q n x).support).card ≤
      width (tall h n)*(top n+1) := by
  let Z := zone (stages h q n) z
  have hz : Z.card ≤ (top n+1)*tall h n + 1 :=
    (zone_count _ _).trans (Nat.add_le_add_right hs.all_count _)
  have sub : (pool A D h q n).filter (fun x => z ∈ (test h q n x).support) ⊆
      Z ∪ Z.image (fun y => n-y) := by
    intro x hx
    obtain ⟨hp,ht⟩ := mem_filter.mp hx
    rcases mem_union.mp ht with ha|ha
    · exact mem_union.mpr (.inl (forward ha))
    have hle := (clear_ends hp).2.2.1
    have hm : n-x ∈ Z := forward ha
    exact mem_union.mpr (.inr (mem_image.mpr ⟨n-x,hm,Nat.sub_sub_self hle⟩))
  apply (card_le_card sub).trans
  apply (card_union_le _ _).trans
  apply (Nat.add_le_add hz (card_image_le.trans hz)).trans
  unfold width
  rw [add_mul 2 (12*_),mul_assoc 12,mul_comm (tall h n)]
  omega

lemma enough (hn : M ≤ n) (he : Even n) (hno : ¬Sum D n) :
    let w := width (tall h n)
    ∃ I ⊆ pool A D h q n, Local I (test h q n) w ∧ w^2*2^w*(2*(band n+3)) ≤ I.card := by
  apply uneven _ _ (fun _ hx => hs.size hx) (hs.freq n) _ (hs.cost hn he hno)
  · unfold width
    omega
  · intro x _
    exact ⟨x,mem_union.mpr (.inl (mem_insert_self _ _))⟩
  exact Nat.mul_pos (by unfold width; omega) (by omega)

noncomputable def options (hs : Schedule A D M h q) (n : ℕ) :=
  if hn : M ≤ n ∧ Even n ∧ ¬Sum D n then (hs.enough hn.1 hn.2.1 hn.2.2).choose else ∅

lemma options_ok (hn : M ≤ n ∧ Even n ∧ ¬Sum D n) :
    let w := width (tall h n)
    hs.options n ⊆ pool A D h q n ∧ Local (hs.options n) (test h q n) w ∧
      w^2*2^w*(2*(band n+3)) ≤ (hs.options n).card := by
  unfold options
  rw [dite_eq_left hn]
  exact (hs.enough hn.1 hn.2.1 hn.2.2).choose_spec

noncomputable def plan (hs : Schedule A D M h q) : Plan where
  need := fun n => M ≤ n ∧ Even n ∧ ¬Sum D n
  pool := hs.options
  trial := test h q
  width := fun n => width (tall h n)
  localBound := fun _ hn => (hs.options_ok hn).2.1
  plenty := fun _ hn => (hs.options_ok hn).2.2

lemma keepEnd (ha : x ∈ A) (hu : x ≤ n) (hm : x ∉ trim D h q n)
    (hb : ∀ y ∈ neigh h q n x, b y = true ↔ y=x ∨ x+y=n)
    (hi : Target M h q n → owner q n ∉ kept A D M h q b) : x ∈ kept A D M h q b := by
  have bx := (hb x (mem_insert_self _ _)).mpr (.inl rfl)
  refine keep_iff.mpr ⟨⟨ha,.inr bx,hs.free hu hm⟩,?_⟩
  intro y hy ht htar _ _ hp
  by_cases he : x+y=n
  · rw [he] at htar hp
    exact hi htar hp
  have hu' : x+y ≤ horizon n := le_trans (by omega) (padding n)
  have hm' := covered htar hu'
  have hy' := ht.2.1.resolve_left (hs.no_fixed hm htar hu')
  have hz : y ∈ neigh h q n x := mem_zone.mpr
    (.inr (mem_inter.mpr ⟨mem_erase.mpr ⟨he,hm'⟩,Wide.localTarget htar hy⟩))
  have he' := ((hb y hz).mp hy').resolve_right he
  apply hm
  rw [trim,mem_biUnion]
  exact ⟨x+y,hm',mem_insert.mpr (.inl (by omega))⟩

lemma hitSum (hx : x ∈ pool A D h q n) (hb : hit (test h q n x) b)
    (hi : Target M h q n → owner q n ∉ kept A D M h q b) : Sum (kept A D M h q b) n := by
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
    Sum (kept A D M h q b) n := by
  by_cases hno : Sum D n
  · exact hs.repaired hno
  by_cases htar : Target M h q n ∧ owner q n ∈ kept A D M h q b
  · exact hs.activeSum htar.1 htar.2
  obtain ⟨x,hx,hb'⟩ := hb n ⟨hn,he,hno⟩
  exact hs.hitSum ((hs.options_ok ⟨hn,he,hno⟩).1 hx) hb' (fun ht hp => htar ⟨ht,hp⟩)

end Schedule

end RecurrentBasis.Repair
