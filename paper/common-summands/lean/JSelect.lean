import Mathlib

open Finset
open scoped Classical
noncomputable section
namespace ShiftBatch

def degree (J : Finset ℕ) (A : ℕ → Finset ℕ) (x : ℕ) :=
  (J.filter (fun j => x ∈ A j)).card

lemma swaps (U J : Finset ℕ) (A : ℕ → Finset ℕ) :
    (∑ i ∈ J, ((U ∩ A i).card:ℝ)) = ∑ x ∈ U, (degree J A x:ℝ) := by
  simp only [degree, ← filter_mem_eq_inter, ← sum_boole, sum_comm (s:=J)]


variable {b : ℝ} {n d k : ℕ}

lemma bin_step (n k : ℕ) : ((n+1:ℕ).choose (k+1):ℝ)*((k+1:ℕ):ℝ) =
    (n+1:ℝ)*(n.choose k) := by exact_mod_cast (Nat.add_one_mul_choose_eq n k).symm

lemma scaled (hb : 0 < b) (h : b*n+k ≤ d) :
    b^k * (n.choose k:ℝ) ≤ d.choose k := by
  induction k generalizing n d with
  | zero => simp
  | succ k ih =>
    cases n with
    | zero => simp
    | succ n =>
      cases d with
      | zero => push_cast at h; have := Nat.cast_nonneg (α:=ℝ) k; nlinarith
      | succ d =>
        push_cast at h
        have hw := ih (n:=n) (d:=d) (by linarith)
        have ht : b*((n:ℝ)+1) ≤ d+1 := by linarith [Nat.cast_nonneg (α:=ℝ) k]
        apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < ((k+1:ℕ):ℝ))
        rw [pow_succ,mul_assoc,bin_step,bin_step]
        calc
          _ = (b*(n+1))*(b^k*n.choose k) := by ring
          _ ≤ _ := mul_le_mul ht hw (by positivity) (by positivity)

lemma keep_ratio (hb : 0 < b) (hk : (k:ℝ)+1 ≤ b*n) (hd : 2*b*n ≤ d) :
    (d:ℝ)*b^k*n.choose (k+1) ≤ (n:ℝ)*d.choose (k+1) := by
  cases n with
  | zero => simp
  | succ n =>
    cases d with
    | zero => simp
    | succ d =>
      have hh := scaled (n:=n) (d:=d) (k:=k) hb (by push_cast at hk hd;linarith)
      apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < ((k+1:ℕ):ℝ))
      rw [mul_assoc,bin_step,mul_assoc (Nat.cast n.succ),bin_step]
      push_cast
      linarith only [mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ ((n:ℝ)+1)*(d+1))]

def meets (U : Finset ℕ) (A : ℕ → Finset ℕ) (T : Finset ℕ) :=
  U.filter fun x => ∀ i ∈ T, x ∈ A i

lemma swap_sets (U J : Finset ℕ) (A : ℕ → Finset ℕ) (k : ℕ) :
    (∑ T ∈ J.powersetCard k, ((meets U A T).card:ℝ)) =
      ∑ x ∈ U, ((degree J A x).choose k:ℝ) := by
  unfold meets
  simp only [← sum_boole]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  have he : ((J.powersetCard k).filter fun T => ∀ i ∈ T, x ∈ A i) =
      (J.filter fun i => x ∈ A i).powersetCard k := by
    ext T
    simp only [mem_filter,mem_powersetCard,subset_iff]
    grind
  rw [sum_boole,he,card_powersetCard]
  rfl

lemma lower_sum (U J : Finset ℕ) (A : ℕ → Finset ℕ) (δ M : ℝ) (k : ℕ)
    (hj : 0 < (J.card:ℝ)) (hd : 0 < δ)
    (hs : ∀ i ∈ J, A i ⊆ U)
    (hb : ∀ i ∈ J, 4*M ≤ ((A i).card:ℝ))
    (hu : δ*U.card ≤ M) (ht : (k:ℝ)+1 ≤ δ*J.card) :
    (J.card.choose (k+1):ℝ) * (2*δ^k*M) ≤
      ∑ T ∈ J.powersetCard (k+1), ((meets U A T).card:ℝ) := by
  let G := U.filter fun x => 2*δ*J.card ≤ (degree J A x:ℝ)
  have hG : G ⊆ U := filter_subset _ _
  have hlo : (J.card:ℝ)*(4*M) ≤ ∑ x ∈ U, (degree J A x:ℝ) := by
    rw [← swaps,← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun i hi => by rw [inter_eq_right.mpr (hs i hi)]; exact hb i hi
  have hhi : (∑ x ∈ U \ G, (degree J A x:ℝ)) ≤ U.card*(2*δ*J.card) := by
    apply le_trans (b:=∑ _x ∈ U \ G, (2*δ*J.card:ℝ))
    · apply sum_le_sum
      intro x hx
      obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hx
      exact (lt_of_not_ge (fun h => h₂ (mem_filter.mpr ⟨h₁,h⟩))).le
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card sdiff_subset)) (by positivity)
  rw [← sum_sdiff hG] at hlo
  have hg : (J.card:ℝ)*(2*M) ≤ ∑ x ∈ G, (degree J A x:ℝ) := by
    linarith only [hlo,hhi,mul_le_mul_of_nonneg_right hu hj.le]
  rw [swap_sets]
  apply le_of_mul_le_mul_left _ hj
  let B : ℝ := δ^k * (J.card.choose (k+1):ℝ)
  have he := mul_le_mul_of_nonneg_right hg (show 0 ≤ B by unfold B; positivity)
  rw [sum_mul] at he
  have ht' : (∑ x ∈ G, (degree J A x:ℝ)*B) ≤
      ∑ x ∈ G, (J.card:ℝ)*((degree J A x).choose (k+1):ℝ) := by
    apply sum_le_sum
    intro x hx
    unfold B
    rw [← mul_assoc]
    exact keep_ratio hd ht (mem_filter.mp hx).2
  have hu' := sum_le_sum_of_subset_of_nonneg (f:=fun x =>
    (J.card:ℝ)*((degree J A x).choose (k+1):ℝ)) hG (fun _ _ _ => by positivity)
  rw [mul_sum]
  exact le_trans (by unfold B; ring_nf; exact le_rfl) (he.trans (ht'.trans hu'))

def richSets (U J : Finset ℕ) (A : ℕ → Finset ℕ) (k : ℕ) (t : ℝ) :=
  (J.powersetCard k).filter fun T => t ≤ ((meets U A T).card:ℝ)

theorem frequency (U J : Finset ℕ) (A : ℕ → Finset ℕ) (δ M : ℝ) (k : ℕ)
    (hj : 0 < (J.card:ℝ)) (hd : 0 < δ) (hm : 0 < M)
    (hs : ∀ i ∈ J, A i ⊆ U)
    (hb : ∀ i ∈ J, 4*M ≤ ((A i).card:ℝ))
    (hu : δ*U.card ≤ M) (ht : (k:ℝ)+1 ≤ δ*J.card) :
    δ^(k+1) * J.card.choose (k+1) ≤
      ((richSets U J A (k+1) (δ^k*M)).card:ℝ) := by
  have hl := lower_sum U J A δ M k hj hd hs hb hu ht
  let t := δ^k*M
  let F := richSets U J A (k+1) t
  let P := J.powersetCard (k+1)
  have hF : F ⊆ P := filter_subset _ _
  have he : (∑ T ∈ P, ((meets U A T).card:ℝ)) ≤
      (J.card.choose (k+1):ℝ)*t+F.card*(U.card:ℝ) := by
    rw [← sum_sdiff hF]
    apply add_le_add
    · apply le_trans (b:=∑ _ ∈ P \ F, t)
      · exact sum_le_sum fun T hT => (lt_of_not_ge fun h =>
          (mem_sdiff.mp hT).2 (mem_filter.mpr ⟨(mem_sdiff.mp hT).1,h⟩)).le
      rw [sum_const,nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (by unfold t; positivity)
      exact_mod_cast (card_le_card (show P \ F ⊆ P from sdiff_subset)).trans_eq (card_powersetCard ..)
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun T _ => Nat.cast_le.mpr (card_le_card (filter_subset _ _))
  apply le_of_mul_le_mul_right _ hm
  have hr := mul_le_mul_of_nonneg_left (hl.trans he) hd.le
  rw [pow_succ]
  change _ ≤ (F.card:ℝ)*M
  unfold t at hr
  linarith only [hr,mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α:=ℝ) F.card)]

/-- A common set exists throughout the positive range of the count bound. -/
theorem common (U J : Finset ℕ) (A : ℕ → Finset ℕ) (δ M : ℝ) (k : ℕ)
    (hj : 0 < (J.card:ℝ)) (hd : 0 < δ) (hm : 0 < M)
    (hs : ∀ i ∈ J, A i ⊆ U)
    (hb : ∀ i ∈ J, 4*M ≤ ((A i).card:ℝ))
    (hu : δ*U.card ≤ M) (ht : (k:ℝ)+1 ≤ δ*J.card) :
    ∃ T ⊆ J, T.card = k+1 ∧ ∃ V : Finset ℕ, V ⊆ U ∧
      δ^k*M ≤ (V.card:ℝ) ∧ ∀ x ∈ V, ∀ i ∈ T, x ∈ A i := by
  obtain ⟨i,hi⟩ := card_pos.mp (Nat.cast_pos.mp hj)
  have hw := hb i hi
  have ha : ((A i).card:ℝ) ≤ U.card := Nat.cast_le.mpr (card_le_card (hs i hi))
  have hd' : δ ≤ 1 := by nlinarith
  have hle : k+1 ≤ J.card := by
    exact_mod_cast ht.trans (mul_le_of_le_one_left hj.le hd')
  have hh := frequency U J A δ M k hj hd hm hs hb hu ht
  have hpos : 0 < J.card.choose (k+1) := Nat.choose_pos hle
  obtain ⟨T,hT⟩ := card_pos.mp (Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hh))
  obtain ⟨hp,ht'⟩ := mem_filter.mp hT
  obtain ⟨hu',hc⟩ := mem_powersetCard.mp hp
  exact ⟨T,hu',hc,meets U A T,filter_subset _ _,ht',fun _ hx => (mem_filter.mp hx).2⟩

end ShiftBatch
