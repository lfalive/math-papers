import SliceHarmonic

/-!
# Harmonic products with one exchange or two incoming labels

The ground set here consists of labels left over after fixing an endpoint
projection. The coefficient for two new labels follows by averaging over one
extension of the old set, then separating the two cases for that label.
-/

noncomputable section
namespace PrimePairSieve.Sparse.Packing.Slice

open Finset
variable {α : Type*} [DecidableEq α] {U S : Finset α} {k d r : ℕ}

/-- Average over a support with r old labels and two new ones. -/
def twice (U : Finset α) (r : ℕ) (f : Arr α) (S : Finset α) : ℝ :=
  (∑ i ∈ U \ S, ∑ j ∈ (U \ S).erase i,
      average S r (fun T => f (insert j (insert i T)))) /
        (((U.card:ℝ)-S.card)*(U.card-S.card-1:ℝ))

/-- One-incoming coefficient for a support of r+1 labels. -/
def oneFactor (n d k r : ℕ) : ℝ :=
  1-(k:ℝ)*(n-k+1)/(((r:ℝ)+1)*(n-d:ℝ))

/-- Two-incoming coefficient for a support of r+2 labels. -/
def twoFactor (n d k r : ℕ) : ℝ :=
  oneFactor n d k (r+1) +
    ((d:ℝ)+1)/((r:ℝ)+1) *
      (rho n d k * oneFactor n (d+1) k (r+1) - oneFactor n d k (r+1))

/-- Double counting the two choices of the distinguished new label. -/
theorem sum_without_diagonal (V : Finset α) (f : α → ℝ) :
    (∑ i ∈ V, ∑ j ∈ V.erase i, f j) = ((V.card:ℝ)-1) * ∑ i ∈ V, f i := by
  rw [sum_congr (rfl : V = V) (fun i hi => sum_erase_eq_sub (f:=f) hi)]
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
  ring

theorem twice_average (f : Arr α) (hs : S ⊆ U) (hr : r ≤ S.card)
    (hd : S.card+1 < U.card) :
    ((S.card:ℝ)+1) * lower U (incoming U (r+1) f) S / ((U.card:ℝ)-S.card) =
      ((S.card:ℝ)-r) * incoming U (r+1) f S + ((r:ℝ)+1)*twice U r f S := by
  let V := U \ S
  let a (j : α) := average S (r+1) (fun T => f (insert j T))
  let b (i j : α) := average S r (fun T => f (insert j (insert i T)))
  have he : ∀ i ∈ V,
      ((S.card:ℝ)+1) * incoming U (r+1) f (insert i S) =
        (((S.card:ℝ)-r) * (∑ j ∈ V.erase i, a j) +
          ((r:ℝ)+1) * (∑ j ∈ V.erase i, b i j)) / ((U.card:ℝ)-S.card-1) := by
    intro i hi
    have hn := (mem_sdiff.mp hi).2
    have hV : U \ insert i S = V.erase i := by
      ext j
      simp [V]
      tauto
    rw [incoming,hV,card_insert_of_notMem hn,Nat.cast_add,Nat.cast_one,←sub_sub,
      ← mul_div_assoc,mul_sum,mul_sum,mul_sum,←sum_add_distrib]
    exact congrArg (· / ((U.card:ℝ)-S.card-1))
      (sum_congr rfl fun j _ => average_insert hn (fun T => f (insert j T)) hr)
  have hv : (V.card:ℝ) = (U.card:ℝ)-S.card := by
    rw [show V = U \ S from rfl,card_sdiff_of_subset hs,Nat.cast_sub (card_le_card hs)]
  rw [lower,mul_sum,sum_congr rfl he]
  simp only [div_eq_mul_inv]
  rw [←sum_mul,sum_add_distrib,← mul_sum,← mul_sum,
    sum_without_diagonal V a,hv]
  have hn : (U.card:ℝ)-S.card ≠ 0 :=
    (sub_pos.mpr (by exact_mod_cast (show S.card < U.card by omega))).ne'
  have ht : (U.card:ℝ)-S.card-1 ≠ 0 :=
    (sub_pos.mpr (by rw [lt_sub_iff_add_lt,add_comm];exact_mod_cast hd)).ne'
  unfold incoming twice
  dsimp only [V,a,b]
  field_simp


theorem incoming_extension {g : Arr α} (hg : Harmonic U k g)
    (hs : S ⊆ U) (hk : k ≤ r+2) (hr : r ≤ S.card) (hc : k ≤ S.card+1)
    (hd : S.card+1 < U.card) :
    lower U (incoming U (r+1) (lifted g (r+2-k))) S =
      oneFactor U.card (S.card+1) k (r+1) * lower U (lifted g (S.card+1-k)) S := by
  rw [lower,lower,mul_sum]
  refine sum_congr rfl ?_
  intro i hi
  have h' := mem_sdiff.mp hi
  have hu := insert_subset h'.1 hs
  have hv := card_insert_of_notMem h'.2
  rw [incoming_lifted hg hk (by omega) (by omega) hu (by omega), hv]
  rfl

theorem incoming_scaled {g : Arr α} (hg : Harmonic U k g)
    (hs : S ⊆ U) (hk : k ≤ r+2) (hr : r ≤ S.card) (hc : k ≤ S.card)
    (hd : S.card+1 < U.card) :
    ((S.card:ℝ)-r) * incoming U (r+1) (lifted g (r+2-k)) S =
      ((S.card:ℝ)-r) * (oneFactor U.card S.card k (r+1)*lifted g (S.card-k) S) := by
  rcases eq_or_lt_of_le hr with he|he
  · rw [he,sub_self,zero_mul,zero_mul]
  rw [incoming_lifted hg hk he hc hs (by omega)]
  rfl

theorem twice_lifted {g : Arr α} (hg : Harmonic U k g)
    (hs : S ⊆ U) (hk : k ≤ r+2) (hr : r ≤ S.card) (hc : k ≤ S.card)
    (hd : S.card+1 < U.card) :
    twice U r (lifted g (r+2-k)) S =
      twoFactor U.card S.card k r * lifted g (S.card-k) S := by
  have h := twice_average (lifted g (r+2-k)) hs hr hd
  rw [incoming_extension hg hs hk hr (by omega) hd,incoming_scaled hg hs hk hr hc hd] at h
  have he : lower U (lifted g (S.card+1-k)) S / ((U.card:ℝ)-S.card) =
      rho U.card S.card k * lifted g (S.card-k) S := by
    rw [show S.card+1-k=S.card-k+1 by omega,
      lower_lifted hg hs (show S.card=k+(S.card-k) by omega),rho]
    have hn : (U.card:ℝ)-S.card ≠ 0 :=
      (sub_pos.mpr (by exact_mod_cast (show S.card < U.card by omega))).ne'
    field_simp
  rw [mul_div_assoc,mul_div_assoc,he] at h
  rw [twoFactor]
  have hn : (r:ℝ)+1 ≠ 0 := by positivity
  field_simp
  linear_combination -h


/-- Degrees just above the old layer contribute zero, including the
case where the conflict consists of every old label and two new ones. -/
theorem twice_top {g : Arr α} (hg : Harmonic U k g)
    (hs : S ⊆ U) (hk : k ≤ r+2) (hr : r ≤ S.card) (hc : S.card < k)
    (hd : S.card+1 < U.card) :
    twice U r (lifted g (r+2-k)) S = 0 := by
  have h := twice_average (lifted g (r+2-k)) hs hr hd
  have h1 : lower U (incoming U (r+1) (lifted g (r+2-k))) S = 0 := by
    by_cases he : k = S.card+1
    · rw [incoming_extension hg hs hk hr (by omega) hd,he,Nat.sub_self,
        show lifted g 0 = g from rfl]
      exact mul_eq_zero_of_right _ (hg S hs (by omega))
    have he' : k = r+1+1 := by omega
    subst k
    rw [lower,Nat.sub_self,show lifted g 0 = g from rfl]
    apply sum_eq_zero
    intro i hi
    obtain ⟨hu,hn⟩ := mem_sdiff.mp hi
    apply incoming_top hg (insert_subset hu hs)
    rw [card_insert_of_notMem hn]
    omega
  have h2 : ((S.card:ℝ)-r) * incoming U (r+1) (lifted g (r+2-k)) S = 0 := by
    by_cases he : r = S.card
    · rw [he,sub_self,zero_mul]
    have he' : k = r+1+1 := by omega
    subst k
    rw [Nat.sub_self,show lifted g 0 = g from rfl,incoming_top hg hs (by omega),mul_zero]
  rw [h1,h2,mul_zero,zero_div,zero_add] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (by positivity)

/-- Diagonal harmonic contribution for two incoming labels. -/
theorem twice_pair {g : Arr α} (hg : Harmonic U k g) (f : Arr α)
    (hk : k ≤ r+2) (hr : r ≤ d) (hc : k ≤ d) (hd : d+1 < U.card) :
    avgPair U d (lifted f (d-k)) (twice U r (lifted g (r+2-k))) =
      twoFactor U.card d k r * (weight U.card d k * degreePair U k f g) := by
  rw [← harmonic_pair hg f hc (by omega : d ≤ U.card),avgPair,avgPair,←mul_div_assoc]
  congr 1
  rw [pairing,pairing,mul_sum]
  refine sum_congr rfl ?_
  intro S hS
  obtain ⟨hs,hd'⟩ := mem_powersetCard.mp hS
  rw [twice_lifted hg hs hk (by omega) (by omega) (by omega),hd']
  ring

/-- A single exchange of two labels on a layer of size d+1. -/
theorem exchange_pair {g : Arr α} (hg : Harmonic U k g) (f : Arr α)
    (hk : k ≤ d+1) (hd : d+1 < U.card) :
    ((d:ℝ)+1) * avgPair U (d+1) (lifted f (d+1-k))
        (incoming U d (lifted g (d+1-k))) =
      ((d:ℝ)+1-(k:ℝ)*(U.card-k+1)/(U.card-(d+1):ℝ)) *
        (weight U.card (d+1) k * degreePair U k f g) := by
  rw [incoming_pair hg f hk (by omega) hk hd,Nat.cast_add,Nat.cast_one]
  have hn : (U.card:ℝ)-(d+1) ≠ 0 :=
    (sub_pos.mpr (by exact_mod_cast hd)).ne'
  field_simp

#print axioms twice_average
#print axioms twice_lifted
#print axioms twice_top
#print axioms twice_pair
#print axioms exchange_pair

end PrimePairSieve.Sparse.Packing.Slice
