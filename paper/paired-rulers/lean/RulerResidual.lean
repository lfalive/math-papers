import RulerInsert
open Finset
open scoped Classical
noncomputable section
namespace JointGrid.Rulers

variable {family : Type} [RulerLists family]

def Fits (r : ℕ) (f : ℕ → ℕ) (S : Finset ℕ) :=
  (∀ i ∈ S, eligible i (f i)) ∧ ∀ n, r ≤ n → Both f (window n ∩ S)

def Works (r : ℕ) (S : Finset ℕ) := ∃ f, Fits r f S

def touch (r : ℕ) (T : Finset ℕ) (a : ℕ) :=
  T.filter fun j => ∃ n, r ≤ n ∧ a ∈ window n ∧ j ∈ window n

def common (r : ℕ) (T : Finset ℕ) (a b : ℕ) :=
  T.filter fun j => ∃ n, r ≤ n ∧ a ∈ window n ∧ b ∈ window n ∧ j ∈ window n

def residual (r : ℕ) (T : Finset ℕ) (f : ℕ → ℕ) (a : ℕ) :=
  (choices a).filter fun x => ∀ n, r ≤ n → a ∈ window n →
    Pass ((window n ∩ T).image f) x ∧ Pass ((window n ∩ T).image (second f)) (2*a-x)

variable {r a b x y n : ℕ} {T : Finset ℕ} {f : ℕ → ℕ}

lemma valid (hx : x ∈ residual r T f a) : eligible a x := by
  obtain ⟨h1,h2⟩ := mem_filter.mp (mem_filter.mp hx).1
  exact ⟨mem_range.mp h1,h2⟩

lemma monoinsert (hn : r ≤ n) (ha : a ∈ window n) :
    window n ∩ T ⊆ touch r T a := by
  intro i hi
  exact mem_filter.mpr ⟨(mem_inter.mp hi).2,n,hn,ha,(mem_inter.mp hi).1⟩

lemma residual_budget (r a : ℕ) (T : Finset ℕ) (f : ℕ → ℕ) :
    (choices a).card ≤ (residual r T f a).card + expense (touch r T a).card := by
  let H := touch r T a
  let L := forbidden (H.image f)
  let R := forbidden (H.image (second f))
  let F := L ∪ R.image (fun z => 2*a-z)
  have he : F.card ≤ expense H.card := by
    have h : F.card ≤ L.card+R.card := (card_union_le _ _).trans (Nat.add_le_add le_rfl card_image_le)
    have hl : 2*L.card ≤ expense H.card := guard_image H f
    have hr : 2*R.card ≤ expense H.card := guard_image H (second f)
    omega
  have hs : choices a \ F ⊆ residual r T f a := by
    intro x hx
    obtain ⟨hc,hf⟩ := mem_sdiff.mp hx
    have ht := mem_range.mp (mem_filter.mp hc).1
    have hl : x ∉ L := fun h => hf (mem_union_left _ h)
    have hr : 2*a-x ∉ R := fun h => hf (mem_union_right _ (mem_image.mpr ⟨_,h,by omega⟩))
    refine mem_filter.mpr ⟨hc,?_⟩
    intro n hn ha
    have hm : window n ∩ T ⊆ H := monoinsert hn ha
    exact ⟨sufficient (away hl (image_mono f hm)),sufficient (away hr (image_mono _ hm))⟩
  exact card_le_card_sdiff_add_card.trans (Nat.add_le_add (card_le_card hs) he)

def put (f : ℕ → ℕ) (a x j : ℕ) := if j = a then x else f j

lemma window_insert (n a : ℕ) (T : Finset ℕ) (ha : a ∈ window n) :
    window n ∩ insert a T = insert a (window n ∩ T) := by
  ext i
  simp only [mem_inter,mem_insert]
  by_cases he : i=a
  · subst i; simp [ha]
  simp [he]

lemma outside_insert (n a : ℕ) (T : Finset ℕ) (ha : a ∉ window n) :
    window n ∩ insert a T = window n ∩ T := by
  ext i
  simp only [mem_inter,mem_insert]
  by_cases he : i=a
  · subst i; simp [ha]
  simp [he]

lemma copy {g : ℕ → ℕ} (ha : a ∉ T) (n : ℕ) (x : ℕ)
    (hg : g = put f a x) :
    (window n ∩ T).image g = (window n ∩ T).image f ∧
    (window n ∩ T).image (second g) = (window n ∩ T).image (second f) := by
  have he (j) (hj : j ∈ window n ∩ T) : g j = f j := by
    have hn : j ≠ a := by rintro rfl;exact ha (mem_inter.mp hj).2
    simp [hg,put,hn]
  exact ⟨image_congr he,image_congr (fun j hj => by rw [second,second,he j hj])⟩

theorem place_iff (hf : Fits r f T) (ha : a ∉ T) :
    x ∈ residual r T f a ↔ Fits r (put f a x) (insert a T) := by
  let g := put f a x
  have hg : g a = x := by simp [g,put]
  constructor
  · intro hx
    refine ⟨?_,?_⟩
    · intro i hi
      by_cases he : i=a
      · subst i;rw [show put f a x a=x from hg];exact valid hx
      rw [put,ite_eq_right he]
      exact hf.1 i ((mem_insert.mp hi).resolve_left he)
    intro n hn
    have hh : Both g (window n ∩ T) := by
      apply both_take (hf.2 n hn) (Subset.refl _)
      intro i hi
      have hi' : i ≠ a := by rintro rfl;exact ha (mem_inter.mp hi).2
      exact ite_eq_right hi'
    by_cases hw : a ∈ window n
    · rw [window_insert _ _ _ hw]
      obtain ⟨h1,h2⟩ := (mem_filter.mp hx).2 n hn hw
      obtain ⟨ht,hu⟩ := copy (f:=f) ha n x (g:=g) rfl
      refine ⟨pass_axis hh.1 ?_,pass_axis hh.2 ?_⟩
      · rw [ht,show put f a x a=x from hg];exact h1
      rw [hu,second,show put f a x a=x from hg];exact h2
    rw [outside_insert _ _ _ hw]
    exact hh
  intro h
  have hv : eligible a x := by rw [← hg]; exact h.1 a (mem_insert_self _ _)
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hv.1,hv.2⟩,?_⟩
  intro n hn hw
  have ht : Both g (insert a (window n ∩ T)) := by
    rw [← window_insert _ _ _ hw]; exact h.2 n hn
  have hm : a ∉ window n ∩ T := fun he => ha (mem_inter.mp he).2
  obtain ⟨he,he'⟩ := copy (f:=f) ha n x (g:=g) rfl
  rw [← he,← he',← hg]
  exact ⟨axis_pass ht.1 hm,axis_pass ht.2 hm⟩

#print axioms place_iff
#print axioms residual_budget
end JointGrid.Rulers
