import MidForest
import MidReserve

namespace GoldbachTransfer.Line
open Finset
open scoped Classical
noncomputable section

variable {α : Type} [AddCancelCommMonoid α]

variable (good : ℕ → Prop) (D : ℕ → ℕ) (t : ℕ → ℤ)
variable (T : ℕ → Finset ℤ) (ch : ℕ → Finset ℕ) (E : ℕ → ℕ → ℤ → ℤ → Prop)
variable (B : ℕ → (ℕ → ℤ) → Finset ℤ)

def available (n : ℕ) (f : ℕ → ℤ) : Finset ℤ :=
  (T n).filter fun y => ∀ i < n,n ∈ ch i → E i n (f i) y

def options (n : ℕ) (f : ℕ → ℤ) := available T ch E n f \ B n f

lemma options_causal (hb : causal B) : causal (options T ch E B) := by
  intro n f g h
  rw [options,options,hb _ _ _ h]
  apply congrArg (fun S => S \ B n g)
  ext y
  simp only [available,mem_filter]
  constructor
  · rintro ⟨hy,he⟩
    exact ⟨hy,fun i hi hh => by rw [←h i hi]; exact he i hi hh⟩
  rintro ⟨hy,he⟩
  exact ⟨hy,fun i hi hh => by rw [h i hi]; exact he i hi hh⟩

lemma options_card (n : ℕ) (f : ℕ → ℤ) (d : ℕ)
    (ha : ∀ i < n,n ∈ ch i → f i ∈ T i)
    (hone : ∀ i < n,n ∈ ch i → ∀ j < n,n ∈ ch j → i=j)
    (hk : d ≤ (T n).card)
    (he : ∀ i < n,n ∈ ch i → ∀ x ∈ T i,many (E i n) d (T n) x) :
    d ≤ (options T ch E B n f).card + (B n f).card := by
  have hc : d ≤ (available T ch E n f).card := by
    by_cases hp : ∃ i < n,n ∈ ch i
    · obtain ⟨i,hi,hh⟩ := hp
      refine le_trans (he i hi hh (f i) (ha i hi hh)) (card_le_card ?_)
      intro y hy
      obtain ⟨hy',hs⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨hy',fun j hj hj' => by rw [←hone i hi hh j hj hj'];exact hs⟩
    refine hk.trans (card_le_card ?_)
    intro y hy
    exact mem_filter.mpr ⟨hy,fun i hi hh => False.elim (hp ⟨i,hi,hh⟩)⟩
  have hs : available T ch E n f ⊆ options T ch E B n f ∪ B n f := by
    intro y hy
    by_cases h : y ∈ B n f
    · exact mem_union_right _ h
    exact mem_union_left _ (mem_sdiff.mpr ⟨hy,h⟩)
  exact hc.trans ((card_le_card hs).trans (card_union_le ..))

/-- A weighted cut condition supplies one compatible pair at all retained times.
    Every edge points forward and every retained time has at most one parent. -/
theorem joint_reserved (w : ℕ → ℤ → ℝ) (μ : ℕ → ℝ) (d : ℕ → ℕ)
    (hd : Monotone D) (ht : Function.Injective t)
    (hb : causal B)
    (hbudget : ∀ n,good n → ∀ f,cost (2*D n) (D n)+(B n f).card < d n)
    (hforward : ∀ i,∀ n ∈ ch i,good i ∧ good n ∧ i<n)
    (hone : ∀ i j n,n ∈ ch i → n ∈ ch j → i=j)
    (hμ : ∀ n,0 ≤ μ n) (hv : ∀ n,((ch n).card+1:ℝ)*μ n ≤ mass (w n) (T n))
    (hm : ∀ n,good n → ∀ U ⊆ T n,μ n ≤ mass (w n) U → d n ≤ U.card)
    (hc : ∀ n,∀ j ∈ ch n,∀ A ⊆ T n,∀ U ⊆ T j,
      μ n ≤ mass (w n) A → μ j ≤ mass (w j) U → ∃ x ∈ A,many (E n j) (d j) U x) :
    ∃ f,(∀ n,good n → f n ∈ T n ∧ f n ∉ B n f) ∧
      (∀ i,∀ n ∈ ch i,E i n (f i) (f n)) ∧
      ∀ a, ∀ s ⊆ Icc a (a+D a),
        (endpoints t f s).card = 2 * s.card ∧ Sidon (endpoints t f s) ∧
        ∀ j ∈ Icc a (a+D a),
          (∃ x ∈ endpoints t f s, ∃ y ∈ endpoints t f s, x+y = t j) ↔ j ∈ s := by
  obtain ⟨U,hu⟩ := prune_all T ch E (fun _ j => d j) w μ hμ hv hc
  have hs : supplied good D (options U ch E B) := by
    intro n hn f hf
    have hc' := options_card U ch E B n f (d n)
      (fun i hi h => (mem_filter.mp (mem_sdiff.mp (hf i hi (hforward _ _ h).1)).1).1)
      (fun i _ h j _ h' => hone i j n h h')
      (hm _ hn _ (hu n).1 (hu n).2.1) (fun i _ h => (hu i).2.2 _ h)
    have he := hbudget n hn f
    omega
  obtain ⟨f,hf,hw⟩ := online_reserved t good D _ hd ht (options_causal _ _ _ _ hb) hs
  refine ⟨f,?_,?_,hw⟩
  · intro n hn
    obtain ⟨ha,hb'⟩ := mem_sdiff.mp (hf n hn)
    exact ⟨(hu n).1 (mem_filter.mp ha).1,hb'⟩
  intro i n hi
  obtain ⟨_,hn,hl⟩ := hforward _ _ hi
  exact (mem_filter.mp (mem_sdiff.mp (hf _ hn)).1).2 i hl hi

end
end GoldbachTransfer.Line

#print axioms GoldbachTransfer.Line.joint_reserved
