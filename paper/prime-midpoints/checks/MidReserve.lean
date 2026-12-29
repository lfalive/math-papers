import MidOnline

/- Restrict a complete choice to arbitrary subwindows. The spare rows
   can be filled from auxiliary integer lists; only retained rows use
   the prescribed lists. -/
namespace GoldbachTransfer.Line
open Finset
open scoped Classical
noncomputable section

variable (t f : ℕ → ℤ)

def endpoints (s : Finset ℕ) := s.biUnion fun i => pair (f i) (t i)

lemma endpoints_bound (s : Finset ℕ) : (endpoints t f s).card ≤ 2 * s.card := by
  rw [mul_comm]
  exact card_biUnion_le_card_mul s (fun i => pair (f i) (t i)) 2 (fun _ _ => card_le_two)

lemma endpoints_split (s a : Finset ℕ) (ha : a ⊆ s) :
    endpoints t f s = endpoints t f a ∪ endpoints t f (s \ a) := by
  have hunion : a ∪ (s \ a) = s := union_sdiff_of_subset ha
  unfold endpoints
  rw [← union_biUnion, hunion]

theorem keep_exact (s a : Finset ℕ) (ha : a ⊆ s)
    (hsize : (endpoints t f s).card = 2 * s.card)
    (hs : Sidon (endpoints t f s)) :
    (endpoints t f a).card = 2 * a.card ∧ Sidon (endpoints t f a) ∧
    ∀ j ∈ s, (∃ x ∈ endpoints t f a, ∃ y ∈ endpoints t f a, x+y = t j) ↔ j ∈ a := by
  have hsplit := endpoints_split t f s a ha
  have h1 := endpoints_bound t f a
  have h2 := endpoints_bound t f (s \ a)
  rw [card_sdiff_of_subset ha] at h2
  have h3 := card_le_card ha
  rw [hsplit] at hsize hs
  have ht := card_union_add_card_inter (endpoints t f a) (endpoints t f (s \ a))
  have hd : Disjoint (endpoints t f a) (endpoints t f (s \ a)) :=
    disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))
  refine ⟨by omega, hs.sub (subset_union_left ..), ?_⟩
  intro j hj
  constructor
  · rintro ⟨x,hx,y,hy,he⟩
    by_contra hja
    have hpair : pair (f j) (t j) ⊆ endpoints t f (s \ a) :=
      fun _ h => mem_biUnion.mpr ⟨j,mem_sdiff.mpr ⟨hj,hja⟩,h⟩
    have hp := hpair (show f j ∈ pair (f j) (t j) by simp [pair])
    have hq := hpair (show t j - f j ∈ pair (f j) (t j) by simp [pair])
    rcases hs x (mem_union_left _ hx) y (mem_union_left _ hy)
        _ (mem_union_right _ hp) _ (mem_union_right _ hq) (by omega) with h | h
    · exact disjoint_left.mp hd hx (h.1.symm ▸ hp)
    · exact disjoint_left.mp hd hx (h.1.symm ▸ hq)
  · intro hja
    have hpair : pair (f j) (t j) ⊆ endpoints t f a :=
      fun _ h => mem_biUnion.mpr ⟨j,hja,h⟩
    exact ⟨f j, hpair (by simp [pair]), t j - f j, hpair (by simp [pair]), by omega⟩

variable (good : ℕ → Prop) (D : ℕ → ℕ)
variable (C : ℕ → (ℕ → ℤ) → Finset ℤ)

def padded (n : ℕ) (g : ℕ → ℤ) :=
  if good n then C n g else Icc (0 : ℤ) (cost (2*D n) (D n) : ℤ)

theorem online_reserved (hd : Monotone D) (ht : Function.Injective t)
    (hc : causal C) (hb : supplied good D C) :
    ∃ g, (∀ n, good n → g n ∈ C n g) ∧
      ∀ a, ∀ s ⊆ Icc a (a+D a),
      (endpoints t g s).card = 2 * s.card ∧ Sidon (endpoints t g s) ∧
      ∀ j ∈ Icc a (a+D a),
        (∃ x ∈ endpoints t g s, ∃ y ∈ endpoints t g s, x+y = t j) ↔ j ∈ s := by
  have hca : causal (padded good D C) := by
    intro n u v e
    rw [padded,padded,hc n u v e]
  have hbs : supplied (fun _ => True) D (padded good D C) := by
    intro n _ u hu
    by_cases hn : good n
    · rw [padded,ite_eq_left hn]
      refine hb n hn u (fun i hi hi' => ?_)
      simpa only [padded,ite_eq_left hi'] using hu i hi trivial
    · rw [padded,ite_eq_right hn,Int.card_Icc]
      omega
  obtain ⟨g,hg,hw⟩ := online (fun _ => True) D t _ hd ht hca hbs
  refine ⟨g,?_,?_⟩
  · intro n hn
    simpa only [padded,ite_eq_left hn] using hg n trivial
  intro a s hsa
  have ha := hw a
  simp only [pool,window,filter_true] at ha
  exact keep_exact t g _ s hsa ha.1 ha.2

end
end GoldbachTransfer.Line

#print axioms GoldbachTransfer.Line.keep_exact
#print axioms GoldbachTransfer.Line.online_reserved
