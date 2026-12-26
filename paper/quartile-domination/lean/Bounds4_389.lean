import Frame389

/-! Soundness of finite sampling profiles, including forced low vertices. -/
open Finset SimpleGraph
namespace WoW389.Probe.Frame
open Pri.Arith Shape WoW389.Probe.Batch
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {E : Frame V} {s : Shape} {p : Plan}

theorem left_over {v : V} (hv : v ∈ E.space) : v ∉ E.force ∧ v ∉ E.roots := by
  have ht := mem_compl.mp hv
  exact ⟨fun h => ht (mem_union_left _ h),fun h => ht (mem_union_right _ h)⟩

theorem count_cap (he : Ready G E) (hs : Fit G E s) (d : ℕ) :
    (E.space.filter (fun v => G.degree v=d)).card ≤ s.cap d := by
  let D := E.space.filter fun v => G.degree v=d
  have hD : D.card ≤ 2 := by
    rw [← he.two]
    exact (card_le_card (filter_subset_filter _ (subset_univ _))).trans (freq_le G d)
  have haux : D.card + ((range E.r).filter (fun j => rootD j = d)).card ≤ 2 := by
    let I := (range E.r).filter fun j => rootD j = d
    have sub : D ∪ I.image E.y ⊆ univ.filter (fun v => G.degree v=d) := by
      intro v hv
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      rcases mem_union.mp hv with ha|hb
      · exact (mem_filter.mp ha).2
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
      obtain ⟨hj,h1⟩ := mem_filter.mp hj
      exact (he.root _ (mem_range.mp hj)).trans h1
    have hd : Disjoint D (I.image E.y) := Finset.disjoint_left.mpr fun _ hx hy =>
      (left_over (mem_filter.mp hx).1).2 (image_subset_image (filter_subset _ _) hy)
    have h := (card_le_card sub).trans (freq_le G d)
    rw [card_union_of_disjoint hd,card_image_of_injOn (he.inj.mono (filter_subset _ _)),he.two] at h
    exact h
  change D.card ≤ _
  rw [cap,hs.r]
  split
  next h =>
    have hz : D = ∅ := by
      refine eq_empty_of_forall_notMem fun x hx => ?_
      obtain ⟨h1,h2⟩ := mem_filter.mp hx
      have := he.leaves x (left_over h1).1
      omega
    simp [hz]
  split
  next h =>
    have ht : D ⊆ low G \ E.force := by
      intro x hx
      obtain ⟨h1,h2⟩ := mem_filter.mp hx
      exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,by omega⟩,(left_over h1).1⟩
    rw [forced,hs.a,← he.amount,← card_sdiff_of_subset he.allLow]
    exact card_le_card ht
  split
  next h =>
    rw [h] at haux
    rcases he.small with hr|hr|hr
    · rw [hr]; exact hD
    · rw [hr]; exact hD
    rw [hr] at haux ⊢
    rw [show ((range 3).filter (fun j => rootD j=3)).card = 1 by decide +kernel] at haux
    omega
  split
  next h =>
    rw [h] at haux
    rcases he.small with hr|hr|hr
    · rw [hr]; exact hD
    · rw [hr] at haux ⊢
      rw [show ((range 2).filter (fun j => rootD j=4)).card = 2 by decide +kernel] at haux
      omega
    rw [hr] at haux ⊢
    rw [show ((range 3).filter (fun j => rootD j=4)).card = 2 by decide +kernel] at haux
    omega
  exact hD

theorem class_rate (he : Ready G E) (hs : Fit G E s) (c : Book) :
    ∑ v ∈ E.space, (c.rate (G.degree v) + c.fee (E.tag G v)) ≤
    acc (fun d => s.cap d * c.rate d) s.n + acc (fun i => s.size i * c.fee i) s.width := by
  rw [sum_add_distrib,acc_eq,acc_eq]
  apply Nat.add_le_add
  · have ht : ∀ v ∈ E.space, G.degree v ∈ range s.n := fun v _ => by
      rw [hs.n]; exact mem_range.mpr (degree_lt_card_verts _)
    rw [← sum_fiberwise_of_maps_to' ht c.rate]
    refine sum_le_sum fun d _ => ?_
    rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ (count_cap he hs d)
  have ht : ∀ v ∈ E.space, E.tag G v ∈ range s.width :=
    fun v _ => mem_range.mpr (tag_lt he hs v)
  rw [← sum_fiberwise_of_maps_to' ht c.fee]
  refine sum_le_sum fun i hi => ?_
  rw [sum_const,smul_eq_mul,hs.size _ (mem_range.mp hi)]
  exact le_rfl

theorem draws {X : Finset V} (he : Ready G E) (hs : Fit G E s)
    (hx : s.scored (E.classes G) p X) :
    X ⊆ E.space ∧ X.card = acc p.quota s.width ∧
    ∀ j, j < E.r → cnt G (E.y j) X = acc (fun i => p.quota i * bit i j) s.width := by
  have hv : X ⊆ E.space := (covered he hs) ▸ hx.1
  refine ⟨hv,?_,?_⟩
  · rw [card_groups he hs hv,acc_eq,acc_eq]
    exact sum_congr rfl fun i hi => hx.2 i (mem_range.mp hi)
  intro j hj
  rw [count_root he hs hv _ hj,acc_eq,acc_eq]
  exact sum_congr rfl fun i hi => by rw [hx.2 _ (mem_range.mp hi)]

theorem disj_boost {X : Finset V} (hv : X ⊆ E.space) : Disjoint (E.boost p) X :=
  Finset.disjoint_left.mpr fun _ h1 h2 => (mem_compl.mp (hv h2)) (boost_sub _ h1)

theorem roots_ok {X : Finset V} (he : Ready G E) (hs : Fit G E s)
    (hx : s.scored (E.classes G) p X) (hp : s.valid p = true)
    (j : ℕ) (hj : j<E.r) :
    E.y j ∈ E.boost p ∪ X ∨ 2 ≤ cnt G (E.y j) (E.boost p ∪ X) := by
  obtain ⟨hv,_,ht⟩ := draws he hs hx
  rw [valid,Bool.and_eq_true] at hp
  have hi : j<s.r := hs.r.symm ▸ hj
  have hy := all_ok hp.2 j hi
  simp only [decide_eq_true_eq] at hy
  rcases hy with hm|hm
  · exact Or.inl (mem_union_left _ (mem_union_right _
      (mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_range.mpr hj,hm⟩,rfl⟩)))
  right
  have hd := root_degree he hs j hi
  rw [cnt_union _ _ (disj_boost hv),boost_count he,ht _ hj,← hs.rt _ hi,← hs.r]
  omega

theorem seed_bound {X : Finset V} (he : Ready G E) (hs : Fit G E s)
    (hx : s.scored (E.classes G) p X) (hp : s.valid p = true) :
    gamma G ≤ s.amount p + (E.space.filter fun v =>
      v ∉ X ∧ cnt G v E.force + touch s.r (E.tag G v) p.mask + cnt G v X < 2).card := by
  obtain ⟨hv,hc,_⟩ := draws he hs hx
  have hsize : (E.boost p ∪ X).card = s.amount p := by
    rw [card_union_of_disjoint (disj_boost hv),boost,
      card_union_of_disjoint ((away he).mono_right (patch_sub p)),he.amount,
      patch_size he,hc,amount,forced,hs.a,hs.r]
  have h := add_bad G (E.boost p ∪ X)
  rw [hsize] at h
  refine h.trans (Nat.add_le_add_left (card_le_card ?_) _)
  intro v hbad
  obtain ⟨_,h1,h2⟩ := mem_filter.mp hbad
  refine mem_filter.mpr ⟨mem_compl.mpr ?_,fun hy => h1 (mem_union_right _ hy),?_⟩
  · intro ht
    rcases mem_union.mp ht with hf|hr
    · exact h1 (mem_union_left _ (mem_union_left _ hf))
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hr
    exact h2.not_ge ((roots_ok he hs hx hp j (mem_range.mp hj)).resolve_left h1)
  · rw [cnt_union _ _ (disj_boost hv),boost_count he,← hs.r] at h2
    exact h2

theorem one_budget (he : Ready G E) (hs : Fit G E s) (hp : s.valid p = true) :
    s.weight p * gamma G ≤ s.weight p * s.amount p +
      ∑ v ∈ E.space, p.weight * fixCount G v (s.roll (E.classes G) p)
        (cnt G v E.force + touch s.r (E.tag G v) p.mask) := by
  let W := s.roll (E.classes G) p
  let b := fun x : W.I => E.space.filter fun v =>
      v ∉ W.pull x ∧ cnt G v E.force + touch s.r (E.tag G v) p.mask + cnt G v (W.pull x) < 2
  have ht : W.mass * gamma G ≤ W.mass * s.amount p + ∑ x ∈ W.slots, (b x).card := by
    have hy := sum_le_sum (s := W.slots) (f := fun _ => gamma G)
      (g := fun x => s.amount p + (b x).card)
      (fun x hx => seed_bound he hs (roll_good s (E.classes G) p tiles_disj x hx) hp)
    simpa only [sum_add_distrib,sum_const,smul_eq_mul,mass] using hy
  have hw : p.weight * W.mass = s.weight p :=
    roll_mass s (E.classes G) p fun i hi => (hs.size i hi).symm
  have hh := Nat.mul_le_mul_left p.weight ht
  rw [mul_add,← mul_assoc,← mul_assoc,hw] at hh
  unfold b at hh
  simp only [card_filter] at hh
  rw [sum_comm,mul_sum] at hh
  simpa only [fixCount,card_filter,W] using hh

theorem sufficient (he : Ready G E) (hs : Fit G E s) {c : Book}
    (ha : s.check c = true) :
    gamma G < 8+2*(low G).card := by
  have hg : ∀ p ∈ c.plans, s.valid p = true := by
    have h := ha
    rw [check,Bool.and_eq_true,money,Bool.and_eq_true,List.all_eq_true] at h
    exact h.1.1
  have heach := lsum_le (fun p => s.weight p * gamma G) (fun p => s.weight p * s.amount p +
      ∑ v ∈ E.space, p.weight * fixCount G v (s.roll (E.classes G) p)
        (cnt G v E.force + touch s.r (E.tag G v) p.mask)) c.plans
        (fun p hp => one_budget he hs (hg p hp))
  rw [lsum_mul,lsum_add,lsum_sum] at heach
  have hsum : lsum s.weight c.plans * gamma G ≤ s.budget c := by
    unfold Shape.budget
    rw [add_assoc]
    refine heach.trans (Nat.add_le_add_left (le_trans ?_ (class_rate he hs c)) _)
    refine sum_le_sum fun v hv => ?_
    have htag := tag_lt he hs v
    have hn : 0 < s.size (E.tag G v) := by
      rw [hs.size _ htag]
      exact card_pos.mpr ⟨v,mem_filter.mpr ⟨hv,rfl⟩⟩
    exact fix_total _ G (E.classes G) ha htag hn v tiles_disj
      (erase_eq hs v hv) (cnt G v E.force) (space_degree he hs v)
  rw [check,Bool.and_eq_true,money,Bool.and_eq_true,decide_eq_true_eq,need,hs.a] at ha
  exact Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt hsum ha.1.2)

#print axioms count_cap
#print axioms seed_bound
#print axioms sufficient
end WoW389.Probe.Frame
