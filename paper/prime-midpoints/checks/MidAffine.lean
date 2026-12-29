import Mathlib

namespace GoldbachTransfer.Line
open Finset
open scoped Classical
noncomputable section

variable {α : Type} [AddCancelCommMonoid α]

def Sidon (A : Finset α) :=
  ∀ a ∈ A,∀ b ∈ A,∀ c ∈ A,∀ d ∈ A,a+b=c+d →
    (a=c ∧ b=d) ∨ (a=d ∧ b=c)

lemma Sidon.insert [DecidableEq α] {A : Finset α} {x : α} (hA : Sidon A)
    (h : ∀ y ∈ A,∀ z ∈ A,∀ u ∈ A,x+y ≠ z+u)
    (h' : ∀ z ∈ A,∀ u ∈ A,x+x ≠ z+u) :
    Sidon (insert x A) := by
  intro a ha b hb c hc d hd he
  have comm : ∀ p q r s : α,p+q=r+s → q+p=r+s := fun p q _ _ h => (add_comm q p).trans h
  rcases mem_insert.mp ha with rfl|ha' <;> rcases mem_insert.mp hb with rfl|hb' <;>
    rcases mem_insert.mp hc with rfl|hc' <;> rcases mem_insert.mp hd with rfl|hd'
  all_goals first
    | exact hA _ ha' _ hb' _ hc' _ hd' he
    | exact False.elim (h' _ hc' _ hd' he)
    | exact False.elim (h' _ ha' _ hb' he.symm)
    | exact False.elim (h _ hb' _ hc' _ hd' he)
    | exact False.elim (h _ ha' _ hc' _ hd' (comm _ _ _ _ he))
    | exact False.elim (h _ hd' _ ha' _ hb' he.symm)
    | exact False.elim (h _ hc' _ ha' _ hb' (comm _ _ _ _ he.symm))
    | exact Or.inl ⟨rfl,add_left_cancel he⟩
    | exact Or.inl ⟨add_right_cancel he,rfl⟩
    | exact Or.inr ⟨rfl,add_left_cancel ((add_comm _ _).trans he.symm).symm⟩
    | exact Or.inr ⟨add_left_cancel ((add_comm _ _).trans he),rfl⟩


abbrev Form := ℤ × ℤ
def fixed (z : ℤ) : Form := (0,z)
def first : Form := (1,0)
def second (t : ℤ) : Form := (-1,t)
def values (U : Finset ℤ) := U.image fixed
def fresh (t : ℤ) : Finset Form := {first,second t}
def labels (U : Finset ℤ) (t : ℤ) := fresh t ∪ values U
def evaluate (p : ℤ) (A : Form) := A.1*p + A.2
def intersectAt (A B : Form) := (B.2-A.2)/(A.1-B.1)

lemma evaluate_add (p : ℤ) (A B : Form) :
    evaluate p (A+B) = evaluate p A + evaluate p B := by
  simp only [evaluate,Prod.fst_add,Prod.snd_add]
  ring

lemma intersect {A B : Form} {p : ℤ} (h : evaluate p A = evaluate p B)
    (hn : A ≠ B) : intersectAt A B = p := by
  unfold evaluate at h
  have he : A.1 ≠ B.1 := by
    intro hh
    apply hn
    exact Prod.ext hh (by rw [hh] at h;exact add_left_cancel h)
  have hf : B.2-A.2=(A.1-B.1)*p := by linarith
  rw [intersectAt,hf,Int.mul_ediv_cancel_left _ (sub_ne_zero.mpr he)]

lemma fixed_mem {A : Form} {U : Finset ℤ} (h : A ∈ values U) : A.1=0 ∧ A.2 ∈ U := by
  obtain ⟨a,ha',rfl⟩ := mem_image.mp h
  exact ⟨rfl,ha'⟩

lemma sidon_fixed {U : Finset ℤ} (hu : Sidon U) : Sidon (values U) := by
  intro a ha b hb c hc d hd he
  obtain ⟨a,ha',rfl⟩ := mem_image.mp ha
  obtain ⟨b,hb',rfl⟩ := mem_image.mp hb
  obtain ⟨c,hc',rfl⟩ := mem_image.mp hc
  obtain ⟨d,hd',rfl⟩ := mem_image.mp hd
  rcases hu _ ha' _ hb' _ hc' _ hd' (congrArg Prod.snd he) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp

lemma labels_sidon {U : Finset ℤ} {t : ℤ} (hu : Sidon U)
    (ht : ∀ a ∈ U,∀ b ∈ U,a+b ≠ t) : Sidon (labels U t) := by
  have hs : Sidon (insert first (values U)) := by
    apply (sidon_fixed hu).insert
    · intro y hy z hz u hu he
      have hf := congrArg Prod.fst he
      simp only [Prod.fst_add,(fixed_mem hy).1,(fixed_mem hz).1,(fixed_mem hu).1,first] at hf
      omega
    intro z hz u hu he
    have hf := congrArg Prod.fst he
    simp only [Prod.fst_add,(fixed_mem hz).1,(fixed_mem hu).1,first] at hf
    omega
  have hf : ∀ z ∈ insert first (values U),0 ≤ z.1 := by
    intro z hz
    rcases mem_insert.mp hz with rfl|hz
    · exact zero_le_one
    exact (fixed_mem hz).1.ge
  rw [labels,fresh,insert_union,singleton_union,insert_comm]
  apply hs.insert
  · intro y hy z hz u hv he
    have ha := congrArg Prod.fst he
    change -1+y.1 = z.1+u.1 at ha
    have hb := hf _ hz
    have hc := hf _ hv
    rcases mem_insert.mp hy with rfl|hy
    · change -1+1 = z.1+u.1 at ha
      have hz' := (mem_insert.mp hz).resolve_left (by
        intro hh;rw [hh] at ha;change -1+1=1+u.1 at ha;omega)
      have hu' := (mem_insert.mp hv).resolve_left (by
        intro hh;rw [hh] at ha;change -1+1=z.1+1 at ha;omega)
      have he' : t+0 = z.2+u.2 := congrArg Prod.snd he
      exact ht _ (fixed_mem hz').2 _ (fixed_mem hu').2 (by omega)
    have := (fixed_mem hy).1
    omega
  intro z hz u hv he
  have ha : (-1:ℤ)+ -1 = z.1+u.1 := congrArg Prod.fst he
  have hb := hf _ hz
  have hc := hf _ hv
  omega


def sums (F J : Finset Form) : Finset Form := (F ×ˢ J).image fun a => a.1+a.2

lemma in_sums {F J : Finset Form} {x y : Form} (hx : x ∈ F) (hy : y ∈ J) :
    x+y ∈ sums F J := mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,rfl⟩

lemma sums_card (F J : Finset Form) : (sums F J).card ≤ F.card*J.card := by
  exact card_image_le.trans (card_product ..).le

def critical (U Z : Finset ℤ) (t : ℤ) : Finset ℤ :=
  let J := labels U t
  ((sums (fresh t) J ×ˢ (sums J J ∪ values Z))).image (fun a => intersectAt a.1 a.2)

def cost (u z : ℕ) := 2*(2+u)*((2+u)*(2+u)+z)

lemma cost_mono {u u' z z' : ℕ} (hu : u ≤ u') (hz : z ≤ z') : cost u z ≤ cost u' z' := by
  unfold cost
  gcongr

theorem critical_card (U Z : Finset ℤ) (t : ℤ) :
    (critical U Z t).card ≤ cost U.card Z.card := by
  let J := labels U t
  have hf : (fresh t).card ≤ 2 := card_le_two
  have hj : J.card ≤ 2+U.card :=
    (card_union_le ..).trans (Nat.add_le_add hf card_image_le)
  have hs : (sums J J ∪ values Z).card ≤ (2+U.card)*(2+U.card)+Z.card :=
    (card_union_le ..).trans (Nat.add_le_add ((sums_card J J).trans (Nat.mul_le_mul hj hj)) card_image_le)
  exact card_image_le.trans ((card_product ..).le.trans
    (Nat.mul_le_mul ((sums_card _ _).trans (Nat.mul_le_mul hf hj)) hs))

variable {U Z : Finset ℤ} {p t : ℤ}

lemma unique_eval (hp : p ∉ critical U Z t) {A B : Form}
    (ha : A ∈ sums (fresh t) (labels U t))
    (hb : B ∈ sums (labels U t) (labels U t) ∪ values Z)
    (he : evaluate p A = evaluate p B) : A=B := by
  by_contra hn
  exact hp (mem_image.mpr ⟨(A,B),mem_product.mpr ⟨ha,hb⟩,intersect he hn⟩)

lemma pair_eval (hp : p ∉ critical U Z t) {A B C D : Form}
    (ha : A ∈ labels U t) (hb : B ∈ labels U t)
    (hc : C ∈ labels U t) (hd : D ∈ labels U t)
    (he : evaluate p (A+B) = evaluate p (C+D)) : A+B=C+D := by
  have aux : ∀ x ∈ labels U t,∀ y ∈ labels U t,
      x+y ∈ sums (fresh t) (labels U t) ∨ (x+y).1=0 := by
    intro x hx y hy
    rcases mem_union.mp hx with h₁|h₁
    · exact Or.inl (in_sums h₁ hy)
    rcases mem_union.mp hy with h₂|h₂
    · rw [add_comm];exact Or.inl (in_sums h₂ hx)
    exact Or.inr (by rw [Prod.fst_add,(fixed_mem h₁).1,(fixed_mem h₂).1,zero_add])
  rcases aux A ha B hb with h₁|h₁
  · exact unique_eval hp h₁ (mem_union_left _ (in_sums hc hd)) he
  rcases aux C hc D hd with h₂|h₂
  · exact (unique_eval hp h₂ (mem_union_left _ (in_sums ha hb)) he.symm).symm
  exact Prod.ext (h₁.trans h₂.symm) (by unfold evaluate at he;rw [h₁,h₂] at he;exact add_left_cancel he)

lemma eval_inj (hp : p ∉ critical U Z t) : Set.InjOn (evaluate p) (labels U t) := by
  intro A hA B hB he
  exact add_left_cancel (pair_eval hp hA hA hA hB (by rw [evaluate_add,evaluate_add,he]))

lemma eval_sidon (hp : p ∉ critical U Z t)
    (hu : Sidon U) (ht : ∀ a ∈ U,∀ b ∈ U,a+b ≠ t) :
    Sidon ((labels U t).image (evaluate p)) := by
  intro a ha b hb c hc d hd he
  obtain ⟨a',ha',rfl⟩ := mem_image.mp ha
  obtain ⟨b',hb',rfl⟩ := mem_image.mp hb
  obtain ⟨c',hc',rfl⟩ := mem_image.mp hc
  obtain ⟨d',hd',rfl⟩ := mem_image.mp hd
  rw [←evaluate_add,←evaluate_add] at he
  rcases labels_sidon hu ht _ ha' _ hb' _ hc' _ hd' (pair_eval hp ha' hb' hc' hd' he) with
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp

lemma reserve (hp : p ∉ critical U Z t) (ht : t ∉ Z)
    {A B : Form} (ha : A ∈ fresh t) (hb : B ∈ labels U t) :
    evaluate p A + evaluate p B ∉ Z := by
  intro h
  let z := evaluate p A + evaluate p B
  have he : evaluate p (A+B) = evaluate p (fixed z) := by simp [z,evaluate,fixed,add_mul];ring
  have hf := unique_eval hp (in_sums ha hb)
    (mem_union_right _ (show fixed z ∈ values Z from mem_image_of_mem _ h)) he
  have hg : A.1+B.1=0 := congrArg Prod.fst hf
  have hh : A.2+B.2=z := congrArg Prod.snd hf
  suffices t=z from ht (this.symm ▸ h)
  rcases mem_union.mp hb with hb'|hb'
  · simp only [fresh,mem_insert,mem_singleton] at ha hb'
    rcases ha with rfl|rfl <;> rcases hb' with rfl|rfl <;>
      simp only [first,second] at hg hh <;> omega
  have hb₀ := (fixed_mem hb').1
  simp only [fresh,mem_insert,mem_singleton] at ha
  rcases ha with rfl|rfl <;> simp only [first,second] at hg <;> omega

def pair (p t : ℤ) : Finset ℤ := {p,t-p}

lemma eval_fresh (p t : ℤ) : (fresh t).image (evaluate p) = pair p t := by
  simp [pair,fresh,evaluate,first,second,sub_eq_add_neg,add_comm]

lemma eval_values (p : ℤ) (U : Finset ℤ) : (values U).image (evaluate p) = U := by
  simp [values,image_image,Function.comp_def,evaluate,fixed]

lemma eval_labels (p t : ℤ) (U : Finset ℤ) :
    (labels U t).image (evaluate p) = pair p t ∪ U := by
  rw [labels,image_union,eval_fresh,eval_values]

theorem extend (hp : p ∉ critical U Z t)
    (hu : Sidon U) (ht : ∀ a ∈ U,∀ b ∈ U,a+b ≠ t) (hz : t ∉ Z) :
    (pair p t).card=2 ∧ Disjoint (pair p t) U ∧ Sidon (pair p t ∪ U) ∧
    ∀ a ∈ pair p t,∀ b ∈ pair p t ∪ U,a+b ∉ Z := by
  have hinj := eval_inj hp
  refine ⟨?_,?_,?_,?_⟩
  · rw [←eval_fresh,card_image_of_injOn (hinj.mono (show ↑(fresh t) ⊆ ↑(labels U t) by
      intro x hx;exact mem_union_left _ hx))]
    have ne : first ≠ second t := by simp [first,second]
    simp [fresh,ne]
  · apply disjoint_left.mpr
    intro x hx hx'
    rw [←eval_fresh] at hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    have hg : a = fixed (evaluate p a) := hinj (mem_union_left _ ha)
      (mem_union_right _ (mem_image_of_mem fixed hx')) (by simp [evaluate,fixed])
    have hs : a.1=0 := congrArg Prod.fst hg
    simp only [fresh,mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl <;> norm_num [first,second] at hs
  · rw [←eval_labels]
    exact eval_sidon hp hu ht
  intro a ha b hb
  rw [←eval_fresh] at ha
  rw [←eval_labels] at hb
  obtain ⟨A,hA,rfl⟩ := mem_image.mp ha
  obtain ⟨B,hB,rfl⟩ := mem_image.mp hb
  exact reserve hp hz hA hB
end
end GoldbachTransfer.Line

#print axioms GoldbachTransfer.Line.labels_sidon
#print axioms GoldbachTransfer.Line.critical_card
#print axioms GoldbachTransfer.Line.extend
