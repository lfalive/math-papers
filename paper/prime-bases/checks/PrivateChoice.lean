import PrivateTargets

namespace RecurrentBasis

def take (A : Set ℕ) (M : ℕ) (h q : ℕ → ℕ) (b : ℕ → Bool) (x : ℕ) : Prop :=
  x ∈ A ∧ (Forced M q x ∨ b x = true) ∧ ¬Blocked M h q x

def keep (A : Set ℕ) (M : ℕ) (h q : ℕ → ℕ) (b : ℕ → Bool) (x : ℕ) : Prop :=
  take A M h q b x ∧ ∀ y ≤ x, take A M h q b y → Target M h q (x+y) →
    x ≠ q (band (x+y)) → ∀ _ : owner q (x+y) < x, ¬keep A M h q b (owner q (x+y))
termination_by x

def chosen (A : Set ℕ) (M : ℕ) (h q : ℕ → ℕ) (b : ℕ → Bool) : Set ℕ :=
  {x | keep A M h q b x}

def Sum (B : Set ℕ) (n : ℕ) : Prop := ∃ x ∈ B, ∃ y ∈ B, x+y = n

def Only (B : Set ℕ) (p n : ℕ) : Prop :=
  ∀ x ∈ B, ∀ y ∈ B, x+y = n → x=p ∨ y=p

variable {A B : Set ℕ} {M t x y j p : ℕ} {h q : ℕ → ℕ} {b : ℕ → Bool}

lemma keep_iff : x ∈ chosen A M h q b ↔
    take A M h q b x ∧ ∀ y ≤ x, take A M h q b y → Target M h q (x+y) →
    x ≠ q (band (x+y)) → owner q (x+y) < x → owner q (x+y) ∉ chosen A M h q b := by
  change keep A M h q b x ↔ _
  rw [keep]
  rfl

lemma inheritChoice : chosen A M h q b ⊆ A :=
  fun _ hx => (keep_iff.mp hx).1.1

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

end Schedule

end RecurrentBasis
