import RepairEdges

namespace RecurrentBasis.Repair

open scoped Classical
noncomputable section

def model (A D : Set ℕ) (M : ℕ) (h q : ℕ → ℕ) :=
  {x | x ∈ A ∧ ¬Bad D M h q x}

def seed (D : Set ℕ) (b : ℕ → Bool) (x : ℕ) := if x ∈ D then true else b x

def admitted (A D : Set ℕ) (M : ℕ) (h q : ℕ → ℕ) (b : ℕ → Bool) (x : ℕ) :=
  x ∈ A ∧ (Locked D M q x ∨ b x = true) ∧ ¬Bad D M h q x

def kept (A D : Set ℕ) (M : ℕ) (h q : ℕ → ℕ) (b : ℕ → Bool) :=
  chosen (model A D M h q) M h q (seed D b)

variable {A D : Set ℕ} {M t x y j p : ℕ} {h q : ℕ → ℕ} {b : ℕ → Bool}

lemma take_iff : take (model A D M h q) M h q (seed D b) x ↔ admitted A D M h q b x := by
  constructor
  · rintro ⟨⟨ha,hb⟩,hc,_⟩
    refine ⟨ha,?_,hb⟩
    by_cases hd : x ∈ D
    · exact .inl (.inl hd)
    rw [seed,ite_eq_right hd] at hc
    exact hc.imp_left Or.inr
  rintro ⟨ha,hb,hc⟩
  refine ⟨⟨ha,hc⟩,?_,?_⟩
  · by_cases hd : x ∈ D
    · exact .inr (by simp [seed,hd])
    rw [seed,ite_eq_right hd]
    exact hb.imp_left fun h => h.resolve_left hd
  rintro ⟨y,hy,hf,ht,hp⟩
  exact hc ⟨y,hy,Or.inr hf,ht,hp⟩

lemma keep_iff : x ∈ kept A D M h q b ↔
    admitted A D M h q b x ∧ ∀ y ≤ x, admitted A D M h q b y → Target M h q (x+y) →
    x ≠ q (band (x+y)) → owner q (x+y) < x → owner q (x+y) ∉ kept A D M h q b := by
  unfold kept
  rw [RecurrentBasis.keep_iff]
  simp only [take_iff]

lemma inheritChoice : kept A D M h q b ⊆ A :=
  fun _ hx => (keep_iff.mp hx).1.1

namespace Schedule

variable (hs : Schedule A D M h q)
include hs

lemma guarantee (ha : x ∈ A) (hf : Locked D M q x) : x ∈ kept A D M h q b := by
  refine keep_iff.mpr ⟨⟨ha,Or.inl hf,hs.unblocked hf⟩,?_⟩
  intro y hy hy' ht hn
  exact ((hy'.2.2) (hs.shield hf hy ht hn)).elim

lemma keyChosen (hj : M+10 ≤ j) : q j ∈ kept A D M h q b :=
  hs.guarantee (hs.key _ hj).mem (.inr (.inr ⟨j,hj,rfl⟩))

lemma prefixSum (ht : t ≤ M) (ha : Sum A t) : Sum (kept A D M h q b) t := by
  obtain ⟨x,hx,y,hy,rfl⟩ := ha
  exact ⟨x,hs.guarantee hx (.inr (.inl (by omega))),y,hs.guarantee hy (.inr (.inl (by omega))),rfl⟩

lemma activeSum (ht : Target M h q t) (hp : owner q t ∈ kept A D M h q b) :
    Sum (kept A D M h q b) t :=
  ⟨_,hs.keyChosen ht.1,_,hp,(hs.targetInfo ht).2.2.2.1⟩

lemma sorted (ht : Target M h q (x+y)) (hp : owner q (x+y) ∈ kept A D M h q b)
    (hx : x ∈ kept A D M h q b) (hy : y ∈ kept A D M h q b) (hl : y ≤ x) :
    y = owner q (x+y) := by
  obtain ⟨_,_,hf,he,_⟩ := hs.targetInfo ht
  by_contra hn
  exact (keep_iff.mp hx).2 y hl (keep_iff.mp hy).1 ht (by omega) (by omega) hp

lemma sole (ht : Target M h q t) (hp : owner q t ∈ kept A D M h q b) :
    Only (kept A D M h q b) (owner q t) t := by
  rintro x hx y hy rfl
  rcases le_total y x with hxy|hxy
  · exact Or.inr (hs.sorted ht hp hx hy hxy)
  rw [add_comm x y] at ht hp ⊢
  exact Or.inl (hs.sorted ht hp hy hx hxy)

lemma individual (hj : M+10 ≤ j) (hp : 0 < p) (hp' : p ≤ h j)
    (hb : p ∈ kept A D M h q b) :
    p < q j ∧ 2^j < p+q j ∧ p+q j < 2^(j+1) ∧ Only (kept A D M h q b) p (p+q j) := by
  obtain ⟨ht,_,he,hl,hu,hpq⟩ := hs.scheduled hj hp hp'
  rw [add_comm p (q j)]
  refine ⟨hpq,hl,hu,?_⟩
  have hh := hs.sole (b := b) ht (by rwa [he])
  rwa [he] at hh

lemma includeAll : D ⊆ kept A D M h q b :=
  fun _ hx => hs.guarantee (hs.sub hx) (.inl hx)

lemma repaired (ht : Sum D t) : Sum (kept A D M h q b) t := by
  obtain ⟨x,hx,y,hy,he⟩ := ht
  exact ⟨x,hs.includeAll hx,y,hs.includeAll hy,he⟩

end Schedule
end
end RecurrentBasis.Repair
