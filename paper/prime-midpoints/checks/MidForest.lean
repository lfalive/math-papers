import MidPrune

namespace GoldbachTransfer
open Finset
open scoped Classical
noncomputable section

variable {α : Type}

lemma many_mono {E : α → α → Prop} {d : ℕ} {B C : Finset α} {x : α}
    (h : many E d B x) (hs : B ⊆ C) : many E d C x :=
  le_trans h (card_le_card (filter_subset_filter _ hs))

lemma erase_several {ι : Type} (s : Finset ι) (w : α → ℝ) (V : Finset α)
    (P : ι → α → Prop) {μ : ℝ}
    (h : ∀ i ∈ s,∀ A ⊆ V,μ ≤ mass w A → ∃ x ∈ A,P i x) :
    mass w V - s.card*μ ≤ mass w (V.filter (fun x => ∀ i ∈ s,P i x)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    specialize ih (fun j hj => h j (mem_insert_of_mem hj))
    let T := V.filter (fun x => ∀ j ∈ s,P j x)
    have ht : mass w (T.filter (fun x => ¬ P i x)) < μ := by
      by_contra! hn
      obtain ⟨x,hx,hp⟩ := h i (mem_insert_self ..) _
        ((filter_subset _ _).trans (filter_subset _ _)) hn
      exact (mem_filter.mp hx).2 hp
    have he : mass w (T.filter (P i)) + mass w (T.filter (fun x => ¬ P i x)) = mass w T := by
      exact sum_filter_add_sum_filter_not T (P i) w
    have hq : V.filter (fun x => ∀ j ∈ insert i s,P j x) = T.filter (P i) := by
      ext x
      simp [T]
      tauto
    rw [hq,card_insert_of_notMem hi]
    push_cast
    change _ ≤ mass w T at ih
    linarith only [ih,he,ht]

variable (V : ℕ → Finset α) (ch : ℕ → Finset ℕ)
    (E : ℕ → ℕ → α → α → Prop) (d : ℕ → ℕ → ℕ)

def core : ℕ → ℕ → Finset α
  | 0,n => V n
  | k+1,n => (V n).filter fun x => ∀ j ∈ ch n,many (E n j) (d n j) (core k j) x

lemma core_le (k n : ℕ) : core V ch E d k n ⊆ V n := by
  cases k
  · exact Subset.refl _
  exact filter_subset _ _

lemma core_chain (n : ℕ) : Antitone (fun k => core V ch E d k n) := by
  apply antitone_nat_of_succ_le
  intro k
  induction k generalizing n with
  | zero => exact core_le V ch E d 1 n
  | succ k ih =>
    intro x hx
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨h₁,fun j hj => many_mono (h₂ j hj) (ih j)⟩

lemma stable (n : ℕ) :
    ∃ k : ℕ,∀ j,core V ch E d k n ⊆ core V ch E d j n := by
  let R := fun u : ℕ => ∃ k,(core V ch E d k n).card=u
  have hh : ∃ u,R u := ⟨_,0,rfl⟩
  obtain ⟨k,hk⟩ := Nat.find_spec hh
  refine ⟨k,?_⟩
  intro j
  rcases le_total j k with h|h
  · exact core_chain V ch E d n h
  have he : (core V ch E d k n).card ≤ (core V ch E d j n).card := by
    rw [hk]
    exact Nat.find_min' hh ⟨j,rfl⟩
  exact (eq_of_subset_of_card_le (core_chain V ch E d n h) he).ge

/-- Simultaneous pruning on a countable directed graph with finite out-neighbourhoods.
    For choosing one compatible value at each vertex, one still needs a rule for the parents. -/
theorem prune_all (w : ℕ → α → ℝ) (μ : ℕ → ℝ)
    (hμ : ∀ n,0 ≤ μ n)
    (hv : ∀ n,((ch n).card+1:ℝ)*μ n ≤ mass (w n) (V n))
    (hc : ∀ n,∀ j ∈ ch n,∀ A ⊆ V n,∀ B ⊆ V j,
      μ n ≤ mass (w n) A → μ j ≤ mass (w j) B → ∃ x ∈ A,many (E n j) (d n j) B x) :
    ∃ T : ℕ → Finset α,∀ n,
      T n ⊆ V n ∧ μ n ≤ mass (w n) (T n) ∧
      ∀ j ∈ ch n,∀ x ∈ T n,many (E n j) (d n j) (T j) x := by
  have hm : ∀ k n,μ n ≤ mass (w n) (core V ch E d k n) := by
    intro k
    induction k with
    | zero =>
      intro n
      rw [core]
      exact le_trans (le_mul_of_one_le_left (hμ n) (by simp)) (hv n)
    | succ k ih =>
      intro n
      rw [core]
      refine le_trans ?_ (erase_several _ _ _ _ (μ:=μ n) ?_)
      · linarith only [hv n]
      intro j hj A hA ha
      exact hc n j hj A hA _ (core_le V ch E d k j) ha (ih j)
  choose k hk using stable V ch E d
  refine ⟨fun n => core V ch E d (k n) n,fun n =>
    ⟨core_le ..,hm _ _,?_⟩⟩
  intro j hj x hx
  have he := hk n (k j+1) hx
  rw [core] at he
  exact (mem_filter.mp he).2 j hj

end
end GoldbachTransfer

#print axioms GoldbachTransfer.core_chain
#print axioms GoldbachTransfer.stable
#print axioms GoldbachTransfer.prune_all
