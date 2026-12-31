import ColourGuard

namespace FiveColours

def Sid (U : List ℕ) :=
  ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, ∀ d ∈ U,
    a+b=c+d → ((a=c ∧ b=d) ∨ (a=d ∧ b=c))

def Keep (U F : List ℕ) :=
  ∀ t ∈ F, ∀ a ∈ U, ∀ b ∈ U, a+b ≠ t

def Consistent (U F : List ℕ) := U.Nodup ∧ Sid U ∧ Keep U F

lemma sid_one {x : ℕ} {U : List ℕ} (h : Sid U)
    (hd : ∀ a ∈ U, ∀ b ∈ U, 2*x≠a+b)
    (ht : ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, x+c≠a+b) : Sid (x::U) := by
  intro a ha b hb c hc d hd' he
  rcases List.mem_cons.mp ha with rfl|hu <;>
    rcases List.mem_cons.mp hb with rfl|hv <;>
    rcases List.mem_cons.mp hc with rfl|hw <;>
    rcases List.mem_cons.mp hd' with rfl|hz <;>
    try omega
  · have := hd c hw d hz
    omega
  · have := ht c hw d hz b hv
    omega
  · have := ht c hw d hz a hu
    omega
  · have := hd a hu b hv
    omega
  · have := ht a hu b hv d hz
    omega
  · have := ht a hu b hv c hw
    omega
  exact h a hu b hv c hw d hz he

lemma avoid_double {x y n : ℕ} {F U : List ℕ}
    (hx : Away x (insertions n F U)) (hy : Away y (insertions n F U)) (hs : x+y=n) :
    ∀ a ∈ U, ∀ b ∈ U, 2*x≠a+b := by
  intro a ha b hb
  by_cases h : a=b
  · have := (unary hx ha).1
    omega
  exact (binary hx hy hs ha hb h).2.1

lemma avoid_cross {x y n : ℕ} {F U : List ℕ}
    (hx : Away x (insertions n F U)) (hy : Away y (insertions n F U)) (hs : x+y=n) :
    ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, x+c≠a+b := by
  intro a ha b hb c hc
  by_cases hac : a=c
  · have := (unary hx hb).1
    omega
  by_cases hbc : b=c
  · have := (unary hx ha).1
    omega
  by_cases hab : a=b
  · have := (binary hx hy hs ha hc hac).1
    omega
  exact ternary hx ha hb hc hab hac hbc

lemma sid_both {x y n : ℕ} {F U : List ℕ}
    (h : Sid U) (hx : Away x (insertions n F U)) (hy : Away y (insertions n F U))
    (hs : x+y=n) (hne : x≠y) (hk : ∀ a ∈ U, ∀ b ∈ U, a+b≠n) :
    Sid (x::y::U) := by
  have hz : y+x=n := by omega
  have h' := sid_one h (avoid_double hy hx hz) (avoid_cross hy hx hz)
  apply sid_one h'
  · intro a ha b hb
    rcases List.mem_cons.mp ha with rfl|hu <;> rcases List.mem_cons.mp hb with rfl|hv
    · omega
    · have := (unary hx hv).2.1
      omega
    · have := (unary hx hu).2.1
      omega
    exact avoid_double hx hy hs a hu b hv
  intro a ha b hb c hc
  rcases List.mem_cons.mp ha with rfl|hu <;>
    rcases List.mem_cons.mp hb with rfl|hv <;>
    rcases List.mem_cons.mp hc with rfl|hw
  · omega
  · have := (unary hy hw).2.1
    omega
  · have := (unary hx hv).1
    omega
  · by_cases hbc : b=c
    · omega
    have := (binary hx hy hs hv hw hbc).2.2
    omega
  · have := (unary hx hu).1
    omega
  · by_cases hac : a=c
    · omega
    have := (binary hx hy hs hu hw hac).2.2
    omega
  · have := hk a hu b hv
    omega
  exact avoid_cross hx hy hs a hu b hv c hw

lemma avoid_future {x n t : ℕ} {F U : List ℕ} (h : Away x (rules n F U)) (ht : t ∈ F) :
    2*x ≠ t := by
  have he : ¬Linear.solve ⟨2,t,0,by decide⟩ x :=
    (away_add.mp h).1 _ (List.mem_map.mpr ⟨t,ht,rfl⟩)
  simpa [Linear.solve] using he

lemma advance {x y n : ℕ} {F U : List ℕ} (hn : n ∉ F)
    (h : Consistent U (n::F)) (hx : Away x (rules n F U)) (hy : Away y (rules n F U))
    (hs : x+y=n) (hne : x≠y) : Consistent (x::y::U) F := by
  obtain ⟨hnd,hsid,hk⟩ := h
  have ax := (away_add.mp hx).2
  have ay := (away_add.mp hy).2
  have nx : x ∉ U := fun h => (unary ax h).1 rfl
  have ny : y ∉ U := fun h => (unary ay h).1 rfl
  refine ⟨by simp [hne,nx,ny,hnd],
    sid_both hsid ax ay hs hne (hk n List.mem_cons_self),?_⟩
  intro t ht a ha b hb
  have hnt : n≠t := fun he => hn (he ▸ ht)
  simp only [List.mem_cons] at ha hb
  rcases ha with rfl|rfl|hu <;> rcases hb with rfl|rfl|hv
  · have := avoid_future hx ht
    omega
  · omega
  · exact (unary ax hv).2.2 _ ht
  · omega
  · have := avoid_future hy ht
    omega
  · exact (unary ay hv).2.2 _ ht
  · have := (unary ax hu).2.2 _ ht
    omega
  · have := (unary ay hu).2.2 _ ht
    omega
  exact hk t (List.mem_cons_of_mem n ht) a hu b hv

#print axioms sid_one
#print axioms sid_both
#print axioms advance
end FiveColours
