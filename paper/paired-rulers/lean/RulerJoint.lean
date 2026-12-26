import RulerGrid
open Finset
open scoped Classical
noncomputable section
namespace JointGrid.Rulers

variable {family : Type} [RulerLists family]

variable {r a b x y n : ℕ} {T V : Finset ℕ} {f : ℕ → ℕ}

omit [RulerLists family] in
lemma pass_miss (h : Pass (insert y V) x) : miss (cross V) x y := by
  have hy := mem_insert_self y V
  intro e he
  simp only [cross,mem_union,mem_singleton,mem_image] at he
  rcases he with (((rfl|⟨⟨i,j⟩,ht,rfl⟩)|⟨⟨i,j⟩,ht,rfl⟩)|⟨i,hi,rfl⟩)|⟨i,hi,rfl⟩
  · have hn : x ≠ y := by rintro rfl; exact h.out hy
    norm_num;omega
  · have hh : i ∈ V ∧ j ∈ V := by
      rcases mem_union.mp ht with ht|ht
      · exact mem_product.mp (mem_filter.mp ht).1
      obtain ⟨z,hz,he⟩ := mem_image.mp ht
      simp only [Prod.mk.injEq] at he
      exact ⟨he.1 ▸ hz,he.2 ▸ hz⟩
    have := h.slant _ (mem_insert_of_mem hh.1) _ (mem_insert_of_mem hh.2) _ hy
    norm_num;omega
  · obtain ⟨hi,hj,_⟩ := mem_offDiag.mp ht
    have := h.slant _ hy _ (mem_insert_of_mem hi) _ (mem_insert_of_mem hj)
    norm_num;omega
  · have := h.mid _ hy _ (mem_insert_of_mem hi)
    norm_num;omega
  have := h.slant _ hy _ hy _ (mem_insert_of_mem hi)
  norm_num;omega

omit [RulerLists family] in
lemma pull_miss (hx : x < 2*a) (hy : y < 2*b)
    {s : Finset Eqn} (h : miss s (2*a-x) (2*b-y)) :
    miss (s.image (pull a b)) x y := by
  intro e he eq
  obtain ⟨i,hi,rfl⟩ := mem_image.mp he
  apply h i hi
  push_cast [Nat.cast_sub hx.le,Nat.cast_sub hy.le]
  dsimp [pull] at eq
  linarith

omit [RulerLists family] in
lemma cross_mono {V W : Finset ℕ} (h : V ⊆ W) : cross V ⊆ cross W := by
  have hd := offDiag_mono h
  unfold cross triangle
  gcongr

def localLines (r : ℕ) (T : Finset ℕ) (f : ℕ → ℕ) (a b : ℕ) :=
  (cross ((common r T a b).image f)).filter fun e =>
    ∃ n, r ≤ n ∧ a ∈ window n ∧ b ∈ window n ∧ e ∈ cross ((window n ∩ T).image f)

def joint (r : ℕ) (T : Finset ℕ) (f : ℕ → ℕ) (a b : ℕ) :=
  localLines r T f a b ∪ (localLines r T (second f) a b).image (pull a b)

lemma local_miss :
    miss (localLines r T f a b) x y ↔ ∀ n, r ≤ n → a ∈ window n → b ∈ window n →
      miss (cross ((window n ∩ T).image f)) x y := by
  constructor
  · intro h n hn ha hb e he
    have hs : window n ∩ T ⊆ common r T a b := by
      intro i hi
      exact mem_filter.mpr ⟨(mem_inter.mp hi).2,n,hn,ha,hb,(mem_inter.mp hi).1⟩
    exact h e (mem_filter.mpr ⟨cross_mono (image_mono _ hs) he,n,hn,ha,hb,he⟩)
  intro h e he
  obtain ⟨n,hn,ha,hb,ht⟩ := (mem_filter.mp he).2
  exact h n hn ha hb e ht

lemma joint_proper : proper (joint r T f a b) := by
  intro e he
  rcases mem_union.mp he with he|he
  · exact cross_proper _ e (mem_filter.mp he).1
  obtain ⟨z,hz,rfl⟩ := mem_image.mp he
  exact cross_proper _ z (mem_filter.mp hz).1

lemma joint_bound (r a b : ℕ) (T : Finset ℕ) (f : ℕ → ℕ) :
    (joint r T f a b).card ≤ cost (common r T a b).card := by
  have h1 (g : ℕ → ℕ) :
      2*(localLines r T g a b).card ≤ cost (common r T a b).card := by
    apply (Nat.mul_le_mul_left 2 (card_filter_le _ _)).trans
    apply (cross_bound _).trans
    unfold cost
    have h : ((common r T a b).image g).card ≤ (common r T a b).card := card_image_le
    gcongr
  apply (card_union_le _ _).trans
  apply (Nat.add_le_add le_rfl card_image_le).trans
  have := h1 f
  have := h1 (second f)
  omega

theorem coexist (hb : b ∉ T) (hx : x ∈ residual r T f a) (hy : y ∈ residual r T f b) :
    x ∈ residual r (insert b T) (put f b y) a ↔ miss (joint r T f a b) x y := by
  let g := put f b y
  have hg : g b = y := by simp [g,put]
  have hb' : second g b = 2*b-y := by rw [second,hg]
  constructor
  · intro hp
    have hh (n) (hn : r ≤ n) (hwa : a ∈ window n) (hwb : b ∈ window n) :
        miss (cross ((window n ∩ T).image f)) x y ∧
        miss (cross ((window n ∩ T).image (second f))) (2*a-x) (2*b-y) := by
      have ht : Pass ((window n ∩ insert b T).image g) x ∧
          Pass ((window n ∩ insert b T).image (second g)) (2*a-x) := (mem_filter.mp hp).2 n hn hwa
      obtain ⟨h1,h2⟩ := copy (f:=f) hb n y (g:=g) rfl
      rw [window_insert _ _ _ hwb,image_insert,image_insert,h1,h2,hg,hb'] at ht
      exact ⟨pass_miss ht.1,pass_miss ht.2⟩
    intro e he
    rcases mem_union.mp he with he|he
    · exact (local_miss.mpr fun n hn ha hb => (hh n hn ha hb).1) e he
    exact pull_miss (valid hx).1 (valid hy).1
      (local_miss.mpr fun n hn ha hb => (hh n hn ha hb).2) e he
  intro hm
  have hm1 : miss (localLines r T f a b) x y := fun e he => hm e (mem_union_left _ he)
  have hm2 : miss (localLines r T (second f) a b) (2*a-x) (2*b-y) :=
    miss_pull (valid hx).1 (valid hy).1 (fun e he => hm e (mem_union_right _ he))
  refine mem_filter.mpr ⟨(mem_filter.mp hx).1,?_⟩
  intro n hn hwa
  change Pass ((window n ∩ insert b T).image g) x ∧
    Pass ((window n ∩ insert b T).image (second g)) (2*a-x)
  obtain ⟨h1,h2⟩ := copy (f:=f) hb n y (g:=g) rfl
  have ht := (mem_filter.mp hx).2 n hn hwa
  by_cases hwb : b ∈ window n
  · rw [window_insert _ _ _ hwb,image_insert,image_insert,h1,h2,hg,hb']
    exact ⟨pass_joint ht.1 (unblocked (local_miss.mp hm1 n hn hwa hwb)) (Subset.refl _),
      pass_joint ht.2 (unblocked (local_miss.mp hm2 n hn hwa hwb)) (Subset.refl _)⟩
  rw [outside_insert _ _ _ hwb,h1,h2]
  exact ht

#print axioms joint_bound
#print axioms coexist
end JointGrid.Rulers
