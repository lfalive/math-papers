import MidWindows

namespace GoldbachTransfer.Line
open Finset
open scoped Classical
noncomputable section

variable {α : Type} [AddCancelCommMonoid α]

variable (good : ℕ → Prop) (D : ℕ → ℕ) (t : ℕ → ℤ)
variable (C : ℕ → (ℕ → ℤ) → Finset ℤ)

def causal := ∀ n f g,(∀ i < n, f i = g i) → C n f = C n g

def pick (A : Finset ℤ) := if h : A.Nonempty then h.choose else 0

lemma picked {A : Finset ℤ} (h : A.Nonempty) : pick A ∈ A := by
  rw [pick,dite_eq_left h]
  exact h.choose_spec

def poolNow (n : ℕ) (f : ℕ → ℤ) :=
  C n f \ critical (history good D t f n) (future D t n) (t n)

lemma causal_pool (hc : causal C) : causal (poolNow good D t C) := by
  intro n f g h
  have he : history good D t f n = history good D t g n := by
    exact biUnion_congr rfl (fun i hi => by rw [h i ((active_mem ..).mp hi).1])
  rw [poolNow,poolNow,he,hc _ _ _ h]

theorem sequential (hc : causal C) :
    ∃ f : ℕ → ℤ,∀ n,f n=pick (C n f) := by
  let F : (n : ℕ) → ((i : ℕ) → i<n → ℤ) → ℤ :=
    fun n v => pick (C n fun i => if hi : i<n then v i hi else 0)
  let f := Nat.lt_wfRel.wf.fix F
  refine ⟨f,?_⟩
  intro n
  have hr : f n = F n (fun i _ => f i) := WellFounded.fix_eq _ _ _
  rw [hr]
  apply congrArg pick
  apply hc
  intro i hi
  rw [dite_eq_left hi]

def supplied :=
  ∀ n,good n → ∀ f,(∀ i < n,good i → f i ∈ C i f) →
    cost (2*D n) (D n) < (C n f).card

theorem online_steps (hd : Monotone D) (ht : Function.Injective t)
    (hc : causal C) (hb : supplied good D C) :
    ∃ f,∀ n,good n → f n ∈ C n f ∧ step good D t f n := by
  obtain ⟨f,hf⟩ := sequential _ (causal_pool good D t C hc)
  refine ⟨f,?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    have he := hb n hn f (fun i hi hg => (ih i hi hg).1)
    have hcc := (critical_card (history good D t f n) (future D t n) (t n)).trans
      (cost_mono (history_card good D t f n hd) (future_card D t n))
    have hex : (poolNow good D t C n f).Nonempty := by
      by_contra h
      have hs : C n f ⊆ critical (history good D t f n) (future D t n) (t n) := by
        intro x hx
        by_contra hx'
        exact h ⟨x,mem_sdiff.mpr ⟨hx,hx'⟩⟩
      exact (not_le.mpr he) ((card_le_card hs).trans hcc)
    have hm : f n ∈ poolNow good D t C n f := by rw [hf n];exact picked hex
    have hw : t n ∉ future D t n := by
      intro hh
      obtain ⟨i,hi,hg⟩ := mem_image.mp hh
      exact (mem_Ioc.mp hi).1.ne (ht hg).symm
    have hs := fun i hi hg => (ih i hi hg).2
    exact ⟨(mem_sdiff.mp hm).1,extend (mem_sdiff.mp hm).2
      (history_sidon good D t f n hs) (history_avoid good D t f n hs) hw⟩

theorem online (hd : Monotone D) (ht : Function.Injective t)
    (hc : causal C) (hb : supplied good D C) :
    ∃ f,(∀ n,good n → f n ∈ C n f) ∧ ∀ a,
      (pool good D t f a).card = 2*(window good D a).card ∧ Sidon (pool good D t f a) := by
  obtain ⟨f,hf⟩ := online_steps good D t C hd ht hc hb
  exact ⟨f,fun n hn => (hf n hn).1,all_windows good D t f hd (fun n hn => (hf n hn).2)⟩

end
end GoldbachTransfer.Line

#print axioms GoldbachTransfer.Line.online_steps
#print axioms GoldbachTransfer.Line.online
