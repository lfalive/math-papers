import CleanMove
import AllCosts
namespace JointGrid.Multi
open Finset MvPolynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {ι : Type*}
open JointGrid.Rulers

variable {family : Type} [RulerLists family]

omit [RulerLists family] in
lemma restrictPair {V W : Finset ℕ} {a b : ℕ} (h : Unblocked W a b) (hs : V ⊆ W) :
    Unblocked V a b :=
  ⟨h.ne,fun _ hi _ hj => h.sum _ (hs hi) _ (hs hj),
    fun _ hi _ hj => h.diff _ (hs hi) _ (hs hj),
    fun _ hi => h.left _ (hs hi),fun _ hi => h.right _ (hs hi)⟩

omit [RulerLists family] in
lemma project_back (σ : ℝ) {a b c d : ℕ}
    (h : σ*(a:ℝ)+σ*(b:ℝ) ≠ σ*(c:ℝ)+σ*(d:ℝ)) : a+b ≠ c+d := by
  intro he
  apply h
  rw [←mul_add,←mul_add,←Nat.cast_add,←Nat.cast_add,he]

variable [Fintype ι] {r n : ℕ} {I : Finset ι} {T : Finset ℕ} {ρ : ι → ℕ}

theorem shadow (hn : r ≤ n) (hiw : ∀ i ∈ I, ρ i ∈ window n)
    (f : ℕ → ℕ) (z : ι → ℕ) (w : ι → ℝ) (b : ℕ → ℝ) (σ : ℝ)
    (hw : ∀ i, w i=σ*(z i:ℝ)) (hb : ∀ j, b j=σ*(f j:ℝ))
    (h1 : ∀ i ∈ I, Pass ((window n ∩ T).image f) (z i))
    (h2 : ∀ U ∈ active r ρ 2, ∀ i j, i ≠ j → ({i,j} : Finset ι)=U →
      Unblocked ((localOld r ρ T U).image f) (z i) (z j))
    (h3 : ∀ U ∈ active r ρ 3, triples U (localOld r ρ T U) b w)
    (h4 : ∀ U ∈ active r ρ 4, fours U w) :
    Clean ((window n ∩ T).image f) z I := by
  have act {k : ℕ} {U : Finset ι} (hU : U ⊆ I) (hc : U.card=k) :
      U ∈ active r ρ k := member hn hc (fun i hi => hiw i (hU hi))
  have sub {U : Finset ι} (hs : U ⊆ I) : window n ∩ T ⊆ localOld r ρ T U := by
    intro i hi
    obtain ⟨ha,hb⟩ := mem_inter.mp hi
    exact mem_filter.mpr ⟨hb,n,hn,ha,fun j hj => hiw j (hs hj)⟩
  refine ⟨h1,?_,?_,?_⟩
  · intro i hi j hj hij
    have hU : ({i,j} : Finset ι) ⊆ I := by simp [Finset.insert_subset_iff,hi,hj]
    exact restrictPair (h2 _ (act hU (by simp [hij])) i j hij rfl) (image_mono _ (sub hU))
  · intro i hi j hj k hk hij hik hjk
    have hU : ({i,j,k} : Finset ι) ⊆ I := by simp [Finset.insert_subset_iff,hi,hj,hk]
    obtain ⟨hp,hq⟩ := h3 _ (act hU (by simp [hij,hik,hjk])) i j k hij hik hjk rfl
    constructor
    · apply project_back σ
      simpa only [hw] using hp
    intro v hv
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
    apply project_back σ
    simpa only [hw,hb] using hq u (sub hU hu)
  intro i hi j hj k hk l hl hij hik hil hjk hjl hkl
  have hU : ({i,j,k,l} : Finset ι) ⊆ I := by simp [Finset.insert_subset_iff,hi,hj,hk,hl]
  have hc : ({i,j,k,l} : Finset ι).card=4 := by simp [hij,hik,hil,hjk,hjl,hkl]
  apply project_back σ
  simpa only [hw] using h4 _ (act hU hc) i j k l hij hik hil hjk hjl hkl rfl

#print axioms shadow
end
end JointGrid.Multi
