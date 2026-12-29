import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Conditional means under one insertion

For a finite family of labels, select an old set of a prescribed composition
and mark a new label of a prescribed colour. Both marginals of the resulting
incidence relation have constant multiplicity. The final theorem bounds the
old, enlarged and difference products with any bounded nonnegative cost.
-/

noncomputable section
namespace PrimePairSieve.Sparse.Incidence

open Finset
variable {α γ : Type*} [DecidableEq α] [DecidableEq γ]

def part (c : α → γ) (S : Finset α) (t : γ) : Finset α :=
  S.filter (fun a => c a = t)

def tally (c : α → γ) (S : Finset α) : γ → ℕ :=
  fun t => (part c S t).card

def bump (l : γ) (p : γ → ℕ) : γ → ℕ :=
  fun t => p t + if l = t then 1 else 0

theorem bump_injective (l : γ) : Function.Injective (bump l) := by
  intro f g h
  funext t
  exact Nat.add_right_cancel (congrFun h t)

theorem tally_insert (c : α → γ) (S : Finset α) (a : α) (ha : a ∉ S) :
    tally c (insert a S) = bump (c a) (tally c S) := by
  funext t
  unfold tally part bump
  rw [filter_insert]
  split
  · have h : a ∉ S.filter (fun x => c x = t) := fun hx => ha (mem_filter.mp hx).1
    rw [card_insert_of_notMem h]
  · rw [Nat.add_zero]

variable [Fintype γ]

def layer (c : α → γ) (U : Finset α) (p : γ → ℕ) : Finset (Finset α) :=
  U.powerset.filter (fun S => tally c S = p)

omit [DecidableEq α] in
@[simp] theorem mem_layer {c : α → γ} {U S : Finset α} {p : γ → ℕ} :
    S ∈ layer c U p ↔ S ⊆ U ∧ tally c S = p := by
  simp [layer]

def edges (c : α → γ) (U : Finset α) (p : γ → ℕ) (l : γ) :
    Finset (Finset α × α) :=
  (layer c U p ×ˢ part c U l).filter (fun e => e.2 ∉ e.1)

def nextSet (e : Finset α × α) : Finset α := insert e.2 e.1

theorem edge_data {c : α → γ} {U : Finset α} {p : γ → ℕ} {l : γ}
    {e : Finset α × α} (he : e ∈ edges c U p l) :
    e.1 ∈ layer c U p ∧ e.2 ∈ U ∧ c e.2 = l ∧ e.2 ∉ e.1 := by
  rw [edges, mem_filter, mem_product, part, mem_filter] at he
  exact ⟨he.1.1, he.1.2.1, he.1.2.2, he.2⟩

theorem edge_next {c : α → γ} {U : Finset α} {p : γ → ℕ} {l : γ}
    {e : Finset α × α} (he : e ∈ edges c U p l) :
    nextSet e ∈ layer c U (bump l p) := by
  obtain ⟨hold, hu, hc, hne⟩ := edge_data he
  obtain ⟨hsub, ht⟩ := mem_layer.mp hold
  exact mem_layer.mpr ⟨insert_subset hu hsub, by rw [nextSet, tally_insert c _ _ hne, ht, hc]⟩

theorem left_degree (c : α → γ) (U : Finset α) (p : γ → ℕ) (l : γ)
    (S : Finset α) (hs : S ∈ layer c U p) :
    ((edges c U p l).filter (fun e => e.1 = S)).card = tally c U l - p l := by
  have f : (edges c U p l).filter (fun e => e.1 = S) =
      (part c U l \ part c S l).image (fun a => (S,a)) := by
    ext e
    rcases e with ⟨T,a⟩
    simp only [mem_filter, mem_image, mem_sdiff, Prod.mk.injEq]
    constructor
    · rintro ⟨he, rfl⟩
      obtain ⟨_, h1, h2, h3⟩ := edge_data he
      exact ⟨a, ⟨mem_filter.mpr ⟨h1,h2⟩,fun h => h3 (mem_filter.mp h).1⟩,rfl,rfl⟩
    · rintro ⟨b, ⟨h1,h2⟩,rfl,rfl⟩
      exact ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hs,h1⟩,
        fun h => h2 (mem_filter.mpr ⟨h,(mem_filter.mp h1).2⟩)⟩,rfl⟩
  have sub : part c S l ⊆ part c U l := by
    intro x hx
    obtain ⟨h1,h2⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨(mem_layer.mp hs).1 h1,h2⟩
  rw [f, card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h),
    card_sdiff_of_subset sub, ← (mem_layer.mp hs).2]
  rfl

theorem right_degree (c : α → γ) (U : Finset α) (p : γ → ℕ) (l : γ)
    (T : Finset α) (ht : T ∈ layer c U (bump l p)) :
    ((edges c U p l).filter (fun e => nextSet e = T)).card = p l + 1 := by
  have f : (edges c U p l).filter (fun e => nextSet e = T) =
      (part c T l).image (fun a => (T.erase a,a)) := by
    ext e
    rcases e with ⟨S,a⟩
    simp only [mem_filter, mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨he, rfl⟩
      obtain ⟨_, _, h2, h3⟩ := edge_data he
      exact ⟨a,mem_filter.mpr ⟨mem_insert_self _ _,h2⟩,
        erase_insert h3,rfl⟩
    · rintro ⟨b,hb,rfl,rfl⟩
      obtain ⟨hmem,hc⟩ := mem_filter.mp hb
      obtain ⟨hsub,hcount⟩ := mem_layer.mp ht
      have h0 : b ∉ T.erase b := notMem_erase _ _
      have h1 : T.erase b ∈ layer c U p := by
        refine mem_layer.mpr ⟨Subset.trans (erase_subset _ _) hsub, bump_injective l ?_⟩
        have h2 := tally_insert c (T.erase b) b h0
        rw [insert_erase hmem,hcount,hc] at h2
        exact h2.symm
      exact ⟨mem_filter.mpr ⟨mem_product.mpr ⟨h1,
        mem_filter.mpr ⟨hsub hmem,hc⟩⟩,h0⟩,insert_erase hmem⟩
  rw [f,card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)]
  change tally c T l = _
  simp [(mem_layer.mp ht).2,bump]

section Means

variable {ι β : Type*}

theorem regular_sum [DecidableEq β] (E : Finset ι) (A : Finset β)
    (π : ι → β) (d : ℕ)
    (hπ : ∀ e ∈ E, π e ∈ A)
    (hd : ∀ x ∈ A, (E.filter fun e => π e = x).card = d) (f : β → ℝ) :
    ∑ e ∈ E, f (π e) = (d : ℝ) * ∑ x ∈ A, f x := by
  rw [← sum_fiberwise_of_maps_to' hπ f, mul_sum]
  refine sum_congr rfl ?_
  intro x hx
  rw [sum_const,hd x hx,nsmul_eq_mul]

theorem regular_mean [DecidableEq β] (E : Finset ι) (A : Finset β)
    (π : ι → β) (d : ℕ)
    (hπ : ∀ e ∈ E, π e ∈ A)
    (hd : ∀ x ∈ A, (E.filter fun e => π e = x).card = d) (f : β → ℝ) (m : ℝ)
    (hm : ∑ x ∈ A, f x = (A.card : ℝ) * m) :
    ∑ e ∈ E, f (π e) = (E.card : ℝ) * m := by
  have h := regular_sum E A π d hπ hd (fun _ => 1)
  simp only [sum_const,nsmul_eq_mul,mul_one] at h
  rw [regular_sum E A π d hπ hd f,hm,h,mul_assoc]

theorem mean_square (E : Finset ι) (f : ι → ℝ) (m : ℝ)
    (hf : ∑ i ∈ E, f i = (E.card : ℝ) * m) :
    (E.card : ℝ) * m^2 ≤ ∑ i ∈ E, (f i)^2 := by
  have h : (0 : ℝ) ≤ ∑ i ∈ E, ((f i)^2 - 2*m*(f i) + m^2) := by
    refine sum_nonneg ?_
    intro i _
    nlinarith [sq_nonneg (f i - m)]
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, hf, sum_const, nsmul_eq_mul] at h
  linarith

theorem capped_mean (E : Finset ι) (f q : ι → ℝ) (m C : ℝ)
    (hf : ∑ i ∈ E, f i = (E.card : ℝ) * m) (hn : ∀ i ∈ E, 0 ≤ f i)
    (hq : ∀ i ∈ E, q i ≤ C) :
    ∑ i ∈ E, q i * f i ≤ C * ((E.card : ℝ) * m) := by
  rw [← hf, mul_sum]
  exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (hq i hi) (hn i hi)

end Means

/-- The product bounds and the second moment of the drop, for each pair
of adjacent compositions. No positivity of the number of incidences is needed. -/
theorem conditional_bounds (c : α → γ) (U : Finset α) (p : γ → ℕ) (l : γ)
    (H : Finset α → ℝ) (q : Finset α × α → ℝ) (h k C : ℝ)
    (h0 : ∀ e ∈ edges c U p l, 0 ≤ H (nextSet e))
    (h1 : ∀ e ∈ edges c U p l, H (nextSet e) ≤ H e.1)
    (hq : ∀ e ∈ edges c U p l, q e ≤ C)
    (hh : ∑ x ∈ layer c U p, H x = ((layer c U p).card : ℝ)*h)
    (hk : ∑ x ∈ layer c U (bump l p), H x = ((layer c U (bump l p)).card : ℝ)*k) :
    let E := edges c U p l
    (∑ e ∈ E, q e * H e.1) ≤ C * ((E.card : ℝ)*h) ∧
    (∑ e ∈ E, q e * H (nextSet e)) ≤ C * ((E.card : ℝ)*k) ∧
    (∑ e ∈ E, q e * (H e.1 - H (nextSet e))) ≤ C * ((E.card : ℝ)*(h-k)) ∧
    (E.card : ℝ)*(h-k)^2 ≤ ∑ e ∈ E, (H e.1 - H (nextSet e))^2 := by
  let E := edges c U p l
  have hp := regular_mean E (layer c U p) Prod.fst _ (fun _ he => (edge_data he).1)
    (left_degree c U p l) H h hh
  have hn := regular_mean E (layer c U (bump l p)) nextSet _ (fun _ he => edge_next he)
    (right_degree c U p l) H k hk
  have hd : ∑ e ∈ E, (H e.1 - H (nextSet e)) = (E.card : ℝ)*(h-k) := by
    rw [sum_sub_distrib, hp, hn, mul_sub]
  exact ⟨capped_mean E _ q h C hp (fun e he => le_trans (h0 e he) (h1 e he)) hq,
    capped_mean E _ q k C hn h0 hq,
    capped_mean E (fun e => H e.1 - H (nextSet e)) q _ C hd
      (fun e he => sub_nonneg.mpr (h1 e he)) hq,
    mean_square E (fun e => H e.1 - H (nextSet e)) _ hd⟩

#print axioms tally_insert
#print axioms left_degree
#print axioms right_degree
#print axioms mean_square
#print axioms conditional_bounds

end PrimePairSieve.Sparse.Incidence
