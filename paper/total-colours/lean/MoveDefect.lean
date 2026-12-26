import SignedRows
namespace SignedRows
open Finset
noncomputable section
variable {I E : Type*} [Fintype E]

def enough (a : I → E → ℤ) (i : I) : Prop :=
  ∃ e f g, e ≠ f ∧ e ≠ g ∧ f ≠ g ∧ a i e ≠ 0 ∧ a i f ≠ 0 ∧ a i g ≠ 0

omit [Fintype E] in
theorem two_deltas {a : I → E → ℤ} {i : I} (h : enough a i) (x : E → Bool) :
    ∃ e f, e ≠ f ∧ a i e ≠ 0 ∧ a i f ≠ 0 ∧ delta a x i e + delta a x i f ≠ 0 := by
  obtain ⟨e,f,g,hef,heg,hfg,he,hf,hg⟩ := h
  by_cases h1 : delta a x i e + delta a x i f = 0
  · by_cases h2 : delta a x i e + delta a x i g = 0
    · refine ⟨f,g,hfg,hf,hg,?_⟩
      have hne : delta a x i e ≠ 0 := by cases hh : x e <;> simp [delta,hh,he]
      omega
    · exact ⟨e,g,heg,he,hg,h2⟩
  · exact ⟨e,f,hef,he,hf,h1⟩

/-- An unsolvable system with exactly one failed row i after assignment x
moves this failure to the other endpoint of any column touching i. -/
theorem move [DecidableEq E] {s : Finset I} {a : I → E → ℤ} {b : I → ℤ}
    (hs : sparse a s) (hno : ¬solves a b s) (x : E → Bool)
    {i : I} (hi : i ∈ s) (hx : ∀ k ∈ s, k ≠ i → val a x k ≠ b k)
    {e : E} (he : a i e ≠ 0) :
    ∃ j ∈ s, j ≠ i ∧ a j e ≠ 0 ∧ ∀ k ∈ s, k ≠ j → val a (flip x e) k ≠ b k := by
  have bad (y : E → Bool) : ∃ k ∈ s, val a y k = b k := by
    by_contra! h
    exact hno ⟨y,h⟩
  obtain ⟨z,hz,hz'⟩ := bad x
  have ezi : z = i := by by_contra h; exact hx z hz h hz'
  subst z
  have hni : val a (flip x e) i ≠ b i := by rw [←hz'];exact flip_in x he
  obtain ⟨j,hj,hj'⟩ := bad (flip x e)
  have affected (k : I) (hk : k ∈ s) (h : val a (flip x e) k = b k) :
      k ≠ i ∧ a k e ≠ 0 := by
    have hn : k ≠ i := by rintro rfl;contradiction
    refine ⟨hn,fun h0 => hx k hk hn ?_⟩
    rw [←flip_out x h0];exact h
  obtain ⟨hji,hje⟩ := affected _ hj hj'
  refine ⟨j,hj,hji,hje,?_⟩
  intro k hk hkj h
  obtain ⟨hki,hke⟩ := affected _ hk h
  exact (hs i hi j hj k hk e he hje hke).elim hji.symm
    (fun hh => hh.elim hki.symm hkj.symm)

/-- Move a single violated inequality off the root. As long as the
violation moves inside the other rows, no root variable changes. -/
theorem repair_root [DecidableEq I] {a : I → E → ℤ} {b : I → ℤ}
    {t : Finset I} {r : I} (hr : r ∉ t) (hs : sparse a (insert r t))
    (hc : connected a t) (hgood : solves a b t) (h : enough a r) :
    solves a b (insert r t) := by
  classical
  obtain ⟨x,hx⟩ := hgood
  by_contra hno
  have bad (y : E → Bool) (hy : ∀ i ∈ t, val a y i ≠ b i) : val a y r = b r := by
    by_contra hn
    apply hno
    refine ⟨y,?_⟩
    intro k hk
    rcases mem_insert.mp hk with rfl|hk
    · exact hn
    exact hy k hk
  have h0 := bad x hx
  obtain ⟨e,f,hef,he,hf,hpair⟩ := two_deltas h x
  have init (k : I) (hk : k ∈ insert r t) (hn : k ≠ r) : val a x k ≠ b k :=
    hx k ((mem_insert.mp hk).resolve_left hn)
  let P (j : I) := ∃ y : E → Bool, val a y r = val a (flip x e) r ∧ y f = x f ∧
    ∀ k ∈ insert r t, k ≠ j → val a y k ≠ b k
  have initial : ∃ j ∈ t, P j := by
    obtain ⟨j,hj,hjr,_,hj'⟩ := move hs hno x (mem_insert_self r t) init he
    exact ⟨j,(mem_insert.mp hj).resolve_left hjr,flip x e,rfl,
      Function.update_of_ne hef.symm _ _,hj'⟩
  have step (i : I) (hi : i ∈ t) (j : I) (hj : j ∈ t) (hP : P i) (hl : linked a i j) :
      P j := by
    by_cases hij : i=j
    · exact hij ▸ hP
    obtain ⟨d,hid,hjd⟩ := hl
    obtain ⟨y,hy,hyf,hyt⟩ := hP
    obtain ⟨k,hk,hki,hkd,hsol⟩ := move hs hno y (mem_insert_of_mem hi) hyt hid
    have only (u : I) (hu : u ∈ insert r t) (hud : a u d ≠ 0) (hui : u ≠ i) : u = j :=
      ((hs i (mem_insert_of_mem hi) j (mem_insert_of_mem hj) u hu d hid hjd hud).resolve_left
        hij |>.resolve_left hui.symm).symm
    have hrd : a r d = 0 := by
      by_contra hn
      have hrj := only r (mem_insert_self _ _) hn (by rintro rfl;contradiction)
      exact hr (hrj.symm ▸ hj)
    have hfd : f ≠ d := by rintro rfl;contradiction
    have hkj := only k hk hkd hki
    subst k
    exact ⟨flip y d,(flip_out y hrd).trans hy,(Function.update_of_ne hfd _ _).trans hyf,hsol⟩
  obtain ⟨j,hj,hjr,hjf,_⟩ := move hs hno x (mem_insert_self r t) init hf
  obtain ⟨y,hy,hyf,hyt⟩ := hc P initial step j ((mem_insert.mp hj).resolve_left hjr)
  obtain ⟨k,hk,hkj,hkf,hsol⟩ := move hs hno y hj hyt hjf
  have hkr : k = r :=
    ((hs j hj r (mem_insert_self _ _) k hk f hjf hf hkf).resolve_left hjr
      |>.resolve_left hkj.symm).symm
  subst k
  have heq := bad (flip y f) (fun i hi => hsol i (mem_insert_of_mem hi)
    (by rintro rfl;contradiction))
  have hdf : delta a y r f = delta a x r f := by simp [delta,hyf]
  rw [flip_val,hy,flip_val,hdf,h0] at heq
  omega

#print axioms move
#print axioms repair_root
end
end SignedRows
