import ColourRules

namespace FiveColours

def Away (x : ℕ) (L : List Linear) := ∀ e ∈ L, ¬e.solve x

lemma away_cons {x d a b : ℕ} {hp : 0 < d} {L : List Linear} :
    Away x (⟨d,a,b,hp⟩ :: L) ↔ d*x+b≠a ∧ Away x L := by
  simp [Away,Linear.solve]

lemma away_add {x : ℕ} {A B : List Linear} :
    Away x (A++B) ↔ Away x A ∧ Away x B := by
  simp [Away,or_imp,forall_and]

lemma away_flat {x : ℕ} {U : List ℕ} {f : ℕ → List Linear} :
    Away x (U.flatMap f) ↔ ∀ a ∈ U, Away x (f a) := by
  constructor
  · intro h a ha e he
    exact h _ (List.mem_flatMap.mpr ⟨a,ha,he⟩)
  intro h e he
  obtain ⟨a,ha,hf⟩ := List.mem_flatMap.mp he
  exact h a ha e hf

lemma unary {x n a : ℕ} {F U : List ℕ} (h : Away x (insertions n F U)) (ha : a ∈ U) :
    x≠a ∧ 3*x≠n+a ∧ ∀ t ∈ F, x+a≠t := by
  induction U with
  | nil => simp at ha
  | cons b U ih =>
    simp only [insertions,away_cons,away_add] at h
    rcases List.mem_cons.mp ha with rfl|hu
    · refine ⟨by omega,by omega,?_⟩
      intro t ht
      have hh : ¬Linear.solve ⟨1,t,a,by decide⟩ x :=
        h.2.2.1.1.1 _ (List.mem_map.mpr ⟨t,ht,rfl⟩)
      simpa [Linear.solve] using hh
    exact ih h.2.2.2 hu

lemma binary {x y n a b : ℕ} {F U : List ℕ}
    (hx : Away x (insertions n F U)) (hy : Away y (insertions n F U)) (hs : x+y=n)
    (ha : a ∈ U) (hb : b ∈ U) (hne : a ≠ b) :
    x+b≠a+a ∧ 2*x≠a+b ∧ 2*x+b≠n+a := by
  induction U with
  | nil => simp at ha
  | cons c U ih =>
    simp only [insertions,away_cons,away_add,away_flat] at hx hy
    rcases List.mem_cons.mp ha with rfl|hu
    · have h := hx.2.2.1.1.2 b ((List.mem_cons.mp hb).resolve_left (Ne.symm hne))
      simp only [two,away_cons] at h
      omega
    rcases List.mem_cons.mp hb with rfl|hv
    · have h := hx.2.2.1.1.2 a hu
      have g := hy.2.2.1.1.2 a hu
      simp only [two,away_cons] at h g
      omega
    exact ih hx.2.2.2 hy.2.2.2 hu hv

lemma avoid_two_of_three {x a b c : ℕ} {U : List ℕ}
    (h : Away x (triples a U)) (hb : b ∈ U) (hc : c ∈ U) (hne : b ≠ c) :
    x+c ≠ a+b ∧ x+b ≠ a+c ∧ x+a ≠ b+c := by
  induction U with
  | nil => simp at hb
  | cons d U ih =>
    rw [triples,away_add,away_flat] at h
    rcases List.mem_cons.mp hb with rfl|hv
    · have hh := h.1 c ((List.mem_cons.mp hc).resolve_left (Ne.symm hne))
      simp only [three,away_cons] at hh
      omega
    rcases List.mem_cons.mp hc with rfl|hw
    · have hh := h.1 b hv
      simp only [three,away_cons] at hh
      omega
    exact ih h.2 hv hw

lemma ternary {x n a b c : ℕ} {F U : List ℕ} (h : Away x (insertions n F U))
    (ha : a ∈ U) (hb : b ∈ U) (hc : c ∈ U) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    x+c ≠ a+b := by
  induction U with
  | nil => simp at ha
  | cons d U ih =>
    simp only [insertions,away_cons,away_add] at h
    rcases List.mem_cons.mp ha with rfl|hu
    · exact (avoid_two_of_three h.2.2.1.2
        ((List.mem_cons.mp hb).resolve_left hab.symm)
        ((List.mem_cons.mp hc).resolve_left hac.symm) hbc).1
    rcases List.mem_cons.mp hb with rfl|hv
    · have := avoid_two_of_three h.2.2.1.2 hu ((List.mem_cons.mp hc).resolve_left hbc.symm) hac
      omega
    rcases List.mem_cons.mp hc with rfl|hw
    · exact (avoid_two_of_three h.2.2.1.2 hu hv hab).2.2
    exact ih h.2.2.2 hu hv hw

#print axioms unary
#print axioms binary
#print axioms ternary
end FiveColours
