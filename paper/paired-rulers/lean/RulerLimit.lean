import RulerResidual
open Finset Filter
open scoped Classical
noncomputable section
namespace JointGrid.Rulers

variable {family : Type} [RulerLists family]

def Critical (r : ℕ) (S : Finset ℕ) :=
  ¬Works r S ∧ ∀ T, T ⊂ S → Works r T

def Differences (A : Set ℕ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, a < b → c < d → b-a=d-c → a=c

omit [RulerLists family] in
theorem sidon_iff (A : Set ℕ) : Sidon A ↔ Differences A := by
  constructor
  · intro h a ha b hb c hc d hd hab hcd he
    have := h a ha d hd b hb c hc (by omega)
    omega
  intro h a ha b hb c hc d hd he
  rcases lt_trichotomy a c with hl|hl|hl
  · exact Or.inr (h a ha c hc d hd b hb hl (by omega) (by omega))
  · exact Or.inl hl
  have := h c hc a ha b hb d hd hl (by omega) (by omega)
  omega

omit [RulerLists family] in
lemma ruler_axis {f : ℕ → ℕ} {S : Finset ℕ} (h : Ruler f S) : Axis f S := by
  refine ⟨h.1,?_⟩
  rw [sidon_iff]
  intro x hx y hy u hu v hv hxy huv he
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hu
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hv
  have h₁ : i ≠ j := fun e => hxy.ne (congrArg f e)
  have h₂ : a ≠ b := fun e => huv.ne (congrArg f e)
  have help {i j a b : ℕ} (hi : i ∈ S) (hj : j ∈ S) (ha : a ∈ S) (hb : b ∈ S)
      (hl : i < j) (hr : a < b) (he : Nat.dist (f i) (f j) = Nat.dist (f a) (f b)) :
      i=a ∧ j=b := Prod.mk.inj (h.2
        (show (i,j) ∈ (S ×ˢ S).filter (fun x => x.1 < x.2) from
          mem_filter.mpr ⟨mem_product.mpr ⟨hi,hj⟩,hl⟩)
        (show (a,b) ∈ (S ×ˢ S).filter (fun x => x.1 < x.2) from
          mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩,hr⟩) he)
  rcases lt_or_gt_of_ne h₁ with hl|hl <;> rcases lt_or_gt_of_ne h₂ with hr|hr
  · exact congrArg f (help hi hj ha hb hl hr (by unfold Nat.dist;omega)).1
  · obtain ⟨rfl,rfl⟩ := help hi hj hb ha hl hr (by unfold Nat.dist;omega)
    omega
  · obtain ⟨rfl,rfl⟩ := help hj hi ha hb hl hr (by unfold Nat.dist;omega)
    omega
  exact congrArg f (help hj hi hb ha hl hr (by unfold Nat.dist;omega)).2

def Global (r : ℕ) (P : ℕ → Prop) :=
  ∃ f, (∀ i, r ≤ i → P i → eligible i (f i)) ∧
    ∀ n, r ≤ n → Both f ((window n).filter (fun i => r ≤ i ∧ P i))

def InRange (r : ℕ) (P : ℕ → Prop) (S : Finset ℕ) := ∀ i ∈ S, r ≤ i ∧ P i

theorem compact_choices {r : ℕ} {P : ℕ → Prop}
    (h : ∀ S, InRange r P S → Works r S) : Global r P := by
  let D (i : ℕ) := r ≤ i ∧ P i
  let B (s : Finset ℕ) := s.filter D
  have hh (s : Finset ℕ) : ∃ f, Fits r f (B s) := h _ (fun _ hi => (mem_filter.mp hi).2)
  choose F hF using hh
  let u := Ultrafilter.of (atTop : Filter (Finset ℕ))
  have big (s : Finset ℕ) : ∀ᶠ t in u, s ⊆ t :=
    (eventually_ge_atTop s).filter_mono (Ultrafilter.of_le atTop)
  have sel (i : ℕ) : ∃ v, D i → ∀ᶠ s in u, F s i = v := by
    by_cases hi : D i
    · have he : ∀ᶠ s in u, ∃ v ∈ (↑(range (2*i)) : Set ℕ), F s i = v := by
        filter_upwards [big {i}] with s hs
        have hj : i ∈ B s := mem_filter.mpr ⟨hs (mem_singleton_self _),hi⟩
        exact ⟨_,mem_range.mpr (((hF s).1 i hj).1),rfl⟩
      obtain ⟨v,_,hv⟩ := (Ultrafilter.eventually_exists_mem_iff (range (2*i)).finite_toSet).mp he
      exact ⟨v,fun _ => hv⟩
    exact ⟨0,fun hf => (hi hf).elim⟩
  choose f hf using sel
  refine ⟨f,?_,?_⟩
  · intro i hi ht
    obtain ⟨s,hs,he⟩ := ((big {i}).and (hf i ⟨hi,ht⟩)).exists
    rw [← he]
    exact (hF s).1 i (mem_filter.mpr ⟨hs (mem_singleton_self _),hi,ht⟩)
  intro n hn
  let M := (window n).filter (fun i => r ≤ i ∧ P i)
  have hd {i : ℕ} (hi : i ∈ M) : D i :=
    (mem_filter.mp hi).2
  have he : ∀ᶠ s in u, ∀ i ∈ M, F s i = f i :=
    (eventually_all_finset _).mpr fun i hi => hf i (hd hi)
  obtain ⟨s,hs,hg⟩ := ((big M).and he).exists
  apply both_take ((hF s).2 n hn) _ (fun i hi => (hg i hi).symm)
  intro i hi
  exact mem_inter.mpr ⟨(mem_filter.mp hi).1,mem_filter.mpr ⟨hs hi,hd hi⟩⟩

theorem finite_criterion {r : ℕ} {P : ℕ → Prop} :
    Global r P ↔ ∀ S, InRange r P S → Works r S := by
  refine ⟨?_,compact_choices⟩
  rintro ⟨f,hf,hw⟩ S hs
  refine ⟨f,fun i hi => hf i (hs i hi).1 (hs i hi).2,?_⟩
  intro n hn
  apply both_take (hw n hn) _ (fun _ _ => rfl)
  intro i hi
  exact mem_filter.mpr ⟨(mem_inter.mp hi).1,hs i (mem_inter.mp hi).2⟩

theorem obstruction {r : ℕ} {P : ℕ → Prop} :
    ¬Global r P ↔ ∃ S, InRange r P S ∧ Critical r S := by
  rw [finite_criterion]
  constructor
  · intro h
    push Not at h
    obtain ⟨M,hM,he⟩ := h
    let Q (n : ℕ) := ∃ S : Finset ℕ, S.card = n ∧ InRange r P S ∧ ¬Works r S
    have hp : ∃ n, Q n := ⟨_,M,rfl,hM,he⟩
    obtain ⟨S,hs,hd,hw⟩ := Nat.find_spec hp
    refine ⟨S,hd,hw,?_⟩
    intro T ht
    by_contra hn
    have hl : T.card < Nat.find hp := (card_lt_card ht).trans_eq hs
    exact (Nat.find_min hp hl) ⟨T,rfl,fun i hi => hd i (ht.1 hi),hn⟩
  rintro ⟨S,hd,hw,_⟩ h
  exact hw (h S hd)

lemma critical_nonempty {r : ℕ} {S : Finset ℕ} (hc : Critical r S) : S.Nonempty := by
  by_contra! h
  subst S
  apply hc.1
  refine ⟨fun _ => 0,by simp,?_⟩
  intro n _
  simp [Both,Axis,Sidon]

#print axioms finite_criterion
#print axioms axis_ruler
#print axioms ruler_axis
#print axioms obstruction
end JointGrid.Rulers
