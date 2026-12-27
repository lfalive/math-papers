import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Orthogonal lifts on finite slices

This file proves the scalar label decomposition used in the nineteen-row
argument. All finite sums and layer maps are defined directly on subsets.
-/

noncomputable section
namespace PrimePairSieve.Sparse.Packing.Slice

open Finset
variable {α : Type*} [DecidableEq α]
variable {d k l t : ℕ} {S U : Finset α}

abbrev Arr (α : Type*) := Finset α → ℝ

/-- Unnormalised deletion sum. -/
def raise (f : Arr α) (S : Finset α) : ℝ := ∑ i ∈ S, f (S.erase i)

/-- Unnormalised extension sum inside a fixed ground set. -/
def lower (U : Finset α) (f : Arr α) (S : Finset α) : ℝ :=
  ∑ i ∈ U \ S, f (insert i S)

/-- Unnormalised inner product on one layer. -/
def pairing (U : Finset α) (d : ℕ) (f g : Arr α) : ℝ :=
  ∑ S ∈ U.powersetCard d, f S * g S

omit [DecidableEq α] in
theorem pairing_comm (U : Finset α) (d : ℕ) (f g : Arr α) :
    pairing U d f g = pairing U d g f := by
  simp [pairing,mul_comm]

omit [DecidableEq α] in
theorem zero_pairing {f : Arr α} (h : pairing U d f f = 0) :
    ∀ S ∈ U.powersetCard d, f S = 0 := by
  unfold pairing at h
  have z := (sum_eq_zero_iff_of_nonneg (fun S _ => mul_self_nonneg (f S))).mp h
  intro S hS
  exact mul_self_eq_zero.mp (z S hS)

theorem adjoint (U : Finset α) (d : ℕ) (f g : Arr α) :
    pairing U (d+1) (raise f) g = pairing U d f (lower U g) := by
  simp only [pairing,raise,lower,sum_mul,mul_sum]
  rw [sum_sigma',sum_sigma']
  refine sum_nbij' (fun p => ⟨p.1.erase p.2, p.2⟩)
    (fun p => ⟨insert p.2 p.1, p.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨S,i⟩ h
    simp only [mem_sigma,mem_powersetCard] at h
    obtain ⟨⟨hs,hd⟩,hi⟩ := h
    exact mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨(erase_subset _ _).trans hs,
      by rw [card_erase_of_mem hi,hd,Nat.add_sub_cancel]⟩,
      mem_sdiff.mpr ⟨hs hi,notMem_erase _ _⟩⟩
  · rintro ⟨S,i⟩ h
    simp only [mem_sigma,mem_powersetCard,mem_sdiff] at h
    obtain ⟨⟨hs,hd⟩,hi,hni⟩ := h
    exact mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨insert_subset hi hs,
      by rw [card_insert_of_notMem hni,hd]⟩,mem_insert_self _ _⟩
  · rintro ⟨S,i⟩ h
    simp only [insert_erase (mem_sigma.mp h).2]
  · rintro ⟨S,i⟩ h
    simp only [erase_insert (mem_sdiff.mp (mem_sigma.mp h).2).2]
  · rintro ⟨S,i⟩ h
    simp only [insert_erase (mem_sigma.mp h).2]

theorem commute (f : Arr α) (hs : S ⊆ U) :
    lower U (raise f) S = raise (lower U f) S +
      ((U.card : ℝ) - 2 * S.card) * f S := by
  let w : α → α → ℝ := fun i j => f (insert i (S.erase j))
  have hleft : lower U (raise f) S =
      ∑ i ∈ U \ S, (f S + ∑ j ∈ S, w i j) := by
    apply sum_congr rfl
    intro i hi
    have hn := (mem_sdiff.mp hi).2
    rw [raise, sum_insert hn, erase_insert hn]
    congr 1
    apply sum_congr rfl
    intro j hj
    have hne : i ≠ j := fun he => hn (he ▸ hj)
    rw [erase_insert_of_ne hne]
  have hright : raise (lower U f) S =
      ∑ j ∈ S, (f S + ∑ i ∈ U \ S, w i j) := by
    apply sum_congr rfl
    intro j hj
    have hh : U \ S.erase j = insert j (U \ S) := by
      ext i
      by_cases he : i = j
      · subst i
        simp [hs hj]
      · simp [he]
    rw [lower,hh,sum_insert (by simp [hj]),insert_erase hj]
  rw [hleft,hright,sum_add_distrib,sum_add_distrib,sum_comm (s := U \ S)]
  simp only [sum_const,nsmul_eq_mul,card_sdiff_of_subset hs,Nat.cast_sub (card_le_card hs)]
  ring

/-- Harmonicity at degree zero is vacuous. -/
def Harmonic (U : Finset α) (k : ℕ) (f : Arr α) : Prop :=
  ∀ S ⊆ U, S.card + 1 = k → lower U f S = 0

/-- Uniform averaging over the immediate predecessors. -/
def rise (f : Arr α) (S : Finset α) : ℝ := raise f S / S.card

def lifted (f : Arr α) : ℕ → Arr α
  | 0 => f
  | t+1 => rise (lifted f t)

theorem raise_lifted (f : Arr α) (t : ℕ) (h : 0 < S.card) :
    raise (lifted f t) S = (S.card : ℝ) * lifted f (t+1) S := by
  have hs : (S.card : ℝ) ≠ 0 := by positivity
  rw [lifted,rise,mul_div_cancel₀ _ hs]

theorem lower_rise (f : Arr α) (U S : Finset α) :
    lower U (rise f) S = lower U (raise f) S / ((S.card : ℝ)+1) := by
  unfold lower
  rw [div_eq_mul_inv,sum_mul]
  exact sum_congr rfl fun i hi => by
    rw [rise,card_insert_of_notMem (mem_sdiff.mp hi).2,Nat.cast_add,Nat.cast_one,div_eq_mul_inv]

/-- The adjoint eigenvalue on harmonic degree `k`, before averaging extensions. -/
theorem lower_lifted {f : Arr α} (hf : Harmonic U k f) (hs : S ⊆ U)
    (ht : S.card = k+t) :
    lower U (lifted f (t+1)) S =
      (((U.card : ℝ)-S.card-k)*((S.card : ℝ)+1-k)/(S.card+1)) * lifted f t S := by
  induction t generalizing S with
  | zero =>
    have hr : raise (lower U f) S = 0 := by
      apply sum_eq_zero
      intro i hi
      apply hf _ ((erase_subset _ _).trans hs)
      rw [card_erase_of_mem hi]
      have := card_pos.mpr ⟨i,hi⟩
      omega
    rw [show lifted f (0+1) = rise f from rfl, show lifted f 0 = f from rfl,lower_rise,commute _ hs,hr,ht,Nat.add_zero]
    ring
  | succ t ih =>
    have hp : 0 < S.card := by omega
    have hh : raise (lower U (lifted f (t+1))) S =
        ((U.card : ℝ)-S.card+1-k)*(S.card-k : ℝ) * lifted f (t+1) S := by
      have step : ∀ i ∈ S, lower U (lifted f (t+1)) (S.erase i) =
          (((U.card : ℝ)-S.card+1-k)*(S.card-k : ℝ)/S.card) * lifted f t (S.erase i) := by
        intro i hi
        have hd : (S.erase i).card = k+t := by rw [card_erase_of_mem hi]; omega
        have ee : ((S.erase i).card : ℝ) = S.card-1 := by
          rw [card_erase_of_mem hi,Nat.cast_sub hp,Nat.cast_one]
        rw [ih ((erase_subset _ _).trans hs) hd,ee]
        ring
      rw [raise,sum_congr rfl step,← mul_sum]
      rw [show (∑ i ∈ S, lifted f t (S.erase i)) = (S.card : ℝ)*lifted f (t+1) S
        from raise_lifted _ _ hp]
      have hn : (S.card : ℝ) ≠ 0 := by positivity
      field_simp
    rw [show lifted f (t+1+1) = rise (lifted f (t+1)) from rfl,lower_rise,commute _ hs,hh]
    ring

/-- The image of this endomorphism is supported on a single layer. -/
def oneLayer (U : Finset α) (d : ℕ) : Arr α →ₗ[ℝ] Arr α where
  toFun f S := if S ∈ U.powersetCard (d+1) then raise (lower U f) S else 0
  map_add' f g := by
    funext S
    by_cases h : S ∈ U.powersetCard (d+1)
    · simp only [Pi.add_apply,h,↓reduceIte,raise,lower,sum_add_distrib]
    · simp only [Pi.add_apply,h,↓reduceIte,add_zero]
  map_smul' a f := by
    funext S
    by_cases h : S ∈ U.powersetCard (d+1)
    · simp only [Pi.smul_apply,h,↓reduceIte,raise,lower,mul_sum,smul_eq_mul,RingHom.id_apply]
    · simp only [Pi.smul_apply,h,↓reduceIte,smul_zero]

lemma lower_ker {f : Arr α} (hf : f ∈ LinearMap.ker (oneLayer U d)) :
    ∀ S ∈ U.powersetCard d, lower U f S = 0 := by
  apply zero_pairing
  rw [← adjoint,pairing]
  apply sum_eq_zero
  intro S hs
  have h := congrFun (LinearMap.mem_ker.mp hf) S
  simp only [oneLayer,LinearMap.coe_mk,AddHom.coe_mk,hs,↓reduceIte,Pi.zero_apply] at h
  rw [h,zero_mul]

lemma disjoint_layer (U : Finset α) (d : ℕ) :
    Disjoint (LinearMap.range (oneLayer U d)) (LinearMap.ker (oneLayer U d)) := by
  rw [Submodule.disjoint_def]
  rintro f ⟨g,hg⟩ hf
  have hz : pairing U (d+1) f f = 0 := by
    calc
      _ = pairing U (d+1) (raise (lower U g)) f := by
        apply sum_congr rfl
        intro S hs
        have h := congrFun hg S
        simp only [oneLayer,LinearMap.coe_mk,AddHom.coe_mk,hs,↓reduceIte] at h
        rw [h]
      _ = 0 := by
        rw [adjoint]
        exact sum_eq_zero fun S hs => by rw [lower_ker hf S hs,mul_zero]
  funext S
  by_cases hs : S ∈ U.powersetCard (d+1)
  · exact zero_pairing hz S hs
  · have h := congrFun hg S
    simpa only [oneLayer,LinearMap.coe_mk,AddHom.coe_mk,hs,↓reduceIte,Pi.zero_apply] using h.symm

/-- At each positive level split an arbitrary array into the lift of
one lower layer and a harmonic remainder. -/
theorem split_layer [Fintype α] (U : Finset α) (d : ℕ) (f : Arr α) :
    ∃ g h : Arr α, Harmonic U (d+1) h ∧
      ∀ S ∈ U.powersetCard (d+1), f S = rise g S + h S := by
  let T := oneLayer U d
  have he : LinearMap.range T ⊔ LinearMap.ker T = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have h := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range T) (LinearMap.ker T)
    have hz : LinearMap.range T ⊓ LinearMap.ker T = ⊥ := disjoint_iff.mp (disjoint_layer U d)
    rw [hz] at h
    simpa using h.trans T.finrank_range_add_finrank_ker
  have hv : f ∈ LinearMap.range T ⊔ LinearMap.ker T := by rw [he]; trivial
  obtain ⟨v,⟨p,hv⟩,h,hh,hf⟩ := Submodule.mem_sup.mp hv
  refine ⟨fun S => ((d:ℝ)+1) * lower U p S,h,?_,?_⟩
  · intro S hs hs'
    exact lower_ker hh S (mem_powersetCard.mpr ⟨hs, Nat.succ.inj hs'⟩)
  intro S hs
  have hvS := congrFun hv S
  simp only [T,oneLayer,LinearMap.coe_mk,AddHom.coe_mk,hs,↓reduceIte] at hvS
  have hn : (d:ℝ)+1 ≠ 0 := by positivity
  rw [← hf, Pi.add_apply,←hvS,rise,raise,raise,←mul_sum,(mem_powersetCard.mp hs).2]
  rw [Nat.cast_add,Nat.cast_one,mul_div_cancel_left₀ _ hn]

/-- Every array on a uniform slice has a harmonic expansion. -/
theorem decomposition [Fintype α] (U : Finset α) (d : ℕ) (f : Arr α) :
    ∃ c : ℕ → Arr α, (∀ k ≤ d, Harmonic U k (c k)) ∧
      ∀ S ∈ U.powersetCard d, f S = ∑ k ∈ range (d+1), lifted (c k) (d-k) S := by
  induction d generalizing f with
  | zero =>
    refine ⟨fun _ => f,?_,?_⟩
    · intro k hk S _ hs
      omega
    intro S _
    simp [lifted]
  | succ d ih =>
    obtain ⟨g,h,hh,hf⟩ := split_layer U d f
    obtain ⟨a,ha,hg⟩ := ih g
    let c : ℕ → Arr α := fun k => if k = d+1 then h else a k
    have hc : ∀ k ≤ d, c k = a k := by
      intro k hk
      simp [c,show k ≠ d+1 by omega]
    refine ⟨c,?_,?_⟩
    · intro k hk
      rcases eq_or_lt_of_le hk with rfl | hk
      · simpa only [c,↓reduceIte] using hh
      rw [hc k (by omega)]
      exact ha k (by omega)
    intro S hs
    have hcard := (mem_powersetCard.mp hs).2
    have hsum : ∀ i ∈ S, g (S.erase i) =
        ∑ k ∈ range (d+1), lifted (a k) (d-k) (S.erase i) := by
      intro i hi
      apply hg
      exact mem_powersetCard.mpr ⟨(erase_subset _ _).trans (mem_powersetCard.mp hs).1,
        by rw [card_erase_of_mem hi,hcard,Nat.add_sub_cancel]⟩
    rw [hf S hs,sum_range_succ,
      show lifted (c (d+1)) (d+1-(d+1)) S = h S by simp [c,lifted]]
    congr 1
    rw [rise,raise,sum_congr rfl hsum,sum_comm,div_eq_mul_inv,sum_mul]
    apply sum_congr rfl
    intro k hk
    have hle : k ≤ d := Nat.le_of_lt_succ (mem_range.mp hk)
    rw [hc k hle, show d+1-k=d-k+1 by omega, lifted, rise, raise, div_eq_mul_inv]

/-- Normalized extension eigenvalue. -/
def rho (n d k : ℕ) : ℝ :=
  (1-(k:ℝ)/(d+1))*(1-(k:ℝ)/((n:ℝ)-d))

/-- Inner product in the uniform law on one layer. -/
def avgPair (U : Finset α) (d : ℕ) (f g : Arr α) : ℝ :=
  pairing U d f g / (U.card.choose d : ℝ)

theorem raise_adjoint (U : Finset α) (d : ℕ) (f g : Arr α) :
    pairing U (d+1) (rise f) g = pairing U d f (lower U g) / ((d:ℝ)+1) := by
  rw [← adjoint,pairing,pairing,div_eq_mul_inv,sum_mul]
  apply sum_congr rfl
  intro S hs
  rw [rise,(mem_powersetCard.mp hs).2,Nat.cast_add,Nat.cast_one]
  ring

theorem step_pair {g : Arr α} (hg : Harmonic U l g) (f : Arr α)
    (hl : l ≤ d) :
    pairing U (d+1) (rise f) (lifted g (d+1-l)) =
    (((U.card:ℝ)-d-l)*((d:ℝ)+1-l)/(d+1)) *
      pairing U d f (lifted g (d-l)) / ((d:ℝ)+1) := by
  rw [show d+1-l=d-l+1 by omega, raise_adjoint]
  congr 1
  rw [pairing,pairing,mul_sum]
  apply sum_congr rfl
  intro S hs
  obtain ⟨hsu,hd⟩ := mem_powersetCard.mp hs
  rw [lower_lifted hg hsu (show S.card=l+(d-l) by omega), hd]
  ring

theorem step_avg {g : Arr α} (hg : Harmonic U l g) (f : Arr α)
    (hl : l ≤ d) (hd : d < U.card) :
    avgPair U (d+1) (rise f) (lifted g (d+1-l)) =
      rho U.card d l * avgPair U d f (lifted g (d-l)) := by
  have hbin : (U.card.choose (d+1) : ℝ)*((d:ℝ)+1) =
      (U.card.choose d:ℝ)*((U.card:ℝ)-d) := by
    have h := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_succ_right_eq U.card d)
    simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_sub hd.le] using h
  have hv : 0 < (U.card:ℝ)-d := by exact sub_pos.mpr (by exact_mod_cast hd)
  have hp : 0 < (U.card.choose d:ℝ) := by exact_mod_cast Nat.choose_pos hd.le
  have hd1 : 0 < (d:ℝ)+1 := by positivity
  have hn := (eq_div_iff hd1.ne').mpr hbin
  rw [avgPair, step_pair hg _ hl, hn, rho, avgPair]
  field_simp

/-- Distinct harmonic degrees are orthogonal on every common layer. -/
theorem orthogonal {g : Arr α} (hg : Harmonic U l g) (f : Arr α)
    (hkl : k < l) (hld : l ≤ d) :
    pairing U d (lifted f (d-k)) (lifted g (d-l)) = 0 := by
  induction d with
  | zero => omega
  | succ d ih =>
    rw [show d+1-k=d-k+1 by omega, show lifted f (d-k+1)=rise (lifted f (d-k)) from rfl]
    by_cases h : l ≤ d
    · rw [step_pair hg _ h, ih h, mul_zero, zero_div]
    have hl : l = d+1 := by omega
    rw [show d+1-l=0 by omega,show lifted g 0 = g from rfl,raise_adjoint]
    have hz : pairing U d (lifted f (d-k)) (lower U g) = 0 := by
      apply sum_eq_zero
      intro S hs
      obtain ⟨hsu,hd⟩ := mem_powersetCard.mp hs
      rw [hg _ hsu (by omega), mul_zero]
    rw [hz,zero_div]

/-- The ratio of binomial coefficients used by the rational checker. -/
def weight (n d k : ℕ) : ℝ :=
  ((n-d).choose k : ℝ) / (d.choose k : ℝ)

theorem weight_step {n : ℕ} (hk : k ≤ d) (hd : d < n) :
    weight n (d+1) k = rho n d k * weight n d k := by
  by_cases he : n-d < k
  · simp [weight,Nat.choose_eq_zero_of_lt he,
      Nat.choose_eq_zero_of_lt (show n-(d+1)<k by omega)]
  have h1 : ((n-(d+1)).choose k:ℝ)*((n:ℝ)-d) =
      ((n-d).choose k:ℝ)*((n:ℝ)-d-k) := by
    have h := Nat.choose_mul_succ_eq (n-(d+1)) k
    rw [show n-(d+1)+1=n-d by omega] at h
    have z := congrArg (Nat.cast : ℕ → ℝ) h
    simpa only [Nat.cast_mul,Nat.cast_sub hd.le,Nat.cast_sub (Nat.le_of_not_lt he)] using z
  have h2 : (d.choose k:ℝ)*((d:ℝ)+1) =
      ((d+1).choose k:ℝ)*((d:ℝ)+1-k) := by
    have z := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_mul_succ_eq d k)
    simpa only [Nat.cast_mul,Nat.cast_sub (show k ≤ d+1 by omega),Nat.cast_add,Nat.cast_one] using z
  have hv : 0 < (n:ℝ)-d := sub_pos.mpr (by exact_mod_cast hd)
  have hp : 0 < (d.choose k:ℝ) := by exact_mod_cast Nat.choose_pos hk
  have hq : 0 < ((d+1).choose k:ℝ) := by exact_mod_cast Nat.choose_pos (show k ≤ d+1 by omega)
  have ht : 0 < (d:ℝ)+1-k := sub_pos.mpr (by exact_mod_cast (show k < d+1 by omega))
  have hd1 : 0 < (d:ℝ)+1 := by positivity
  rw [weight, rho, weight,(eq_div_iff hv.ne').mpr h1,(eq_div_iff ht.ne').mpr h2.symm]
  field_simp

lemma high_zero {f : Arr α} (hf : Harmonic U k f) (hk : U.card < 2*k) :
    ∀ S ∈ U.powersetCard k, f S = 0 := by
  have hh : pairing U (k+1) (raise f) (raise f) =
      ((U.card:ℝ)-2*k)*pairing U k f f := by
    rw [adjoint, pairing, pairing, mul_sum]
    apply sum_congr rfl
    intro S hs
    obtain ⟨hsu,hd⟩ := mem_powersetCard.mp hs
    have h : raise (lower U f) S = 0 := by
      apply sum_eq_zero
      intro i hi
      apply hf _ ((erase_subset _ _).trans hsu)
      rw [card_erase_of_mem hi]
      have := card_pos.mpr ⟨i,hi⟩
      omega
    rw [commute _ hsu,h,hd]
    ring
  have hn : 0 ≤ pairing U (k+1) (raise f) (raise f) :=
    sum_nonneg fun _ _ => mul_self_nonneg _
  have hp : 0 ≤ pairing U k f f := sum_nonneg fun _ _ => mul_self_nonneg _
  have he : (U.card:ℝ)-2*k < 0 := sub_neg.mpr (by exact_mod_cast hk)
  apply zero_pairing
  exact le_antisymm (le_of_not_gt fun h => (not_lt_of_ge (hh ▸ hn)) (mul_neg_of_neg_of_pos he h)) hp

/-- Inner product on degree k rescaled at the initial layer. -/
def degreePair (U : Finset α) (k : ℕ) (f g : Arr α) : ℝ :=
  avgPair U k f g / weight U.card k k

/-- Same-degree inner products on a shell. The formula extends past the
last nonzero layer because the weight vanishes there. -/
theorem harmonic_pair {g : Arr α} (hg : Harmonic U k g) (f : Arr α)
    (hk : k ≤ d) (hd : d ≤ U.card) :
    avgPair U d (lifted f (d-k)) (lifted g (d-k)) =
    weight U.card d k * degreePair U k f g := by
  induction d, hk using Nat.le_induction with
  | base =>
    rw [Nat.sub_self,show lifted f 0 = f from rfl,show lifted g 0 = g from rfl]
    by_cases hu : U.card < 2*k
    · have hz : avgPair U k f g = 0 := by
        rw [avgPair,pairing]
        have hv := high_zero hg hu
        rw [sum_eq_zero (fun S hs => by rw [hv S hs,mul_zero]),zero_div]
      rw [degreePair,hz,zero_div,mul_zero]
    have hw : weight U.card k k ≠ 0 := by
      have h : 0 < ((U.card-k).choose k:ℝ) := by
        exact_mod_cast Nat.choose_pos (show k ≤ U.card-k by omega)
      simpa [weight] using h.ne'
    rw [degreePair,mul_div_cancel₀ _ hw]
  | succ d h ih =>
    have hh : lifted f (d+1-k) = rise (lifted f (d-k)) := by
      rw [show d+1-k=d-k+1 by omega]
      rfl
    rw [hh,step_avg hg _ h hd,ih (by omega),weight_step h hd,mul_assoc]

/-- The extra factor for the average over supports that contain the
new label. -/
theorem incoming_factor {n r : ℕ} (hd : d < n) (hr : 0 < r) :
    1 + (rho n d k-1)/((r:ℝ)/(d+1)) =
      1-((k:ℝ)*(n-k+1))/(r*((n:ℝ)-d)) := by
  have hv : 0 < (n:ℝ)-d := sub_pos.mpr (by exact_mod_cast hd)
  rw [rho]
  field_simp
  ring

/-- Averaging two nested layers computes the weight at the larger layer. -/
theorem nested_pair {g : Arr α} (hg : Harmonic U k g) (f : Arr α)
    (hk : k ≤ d) (hd : d < U.card) :
    avgPair U (d+1) (rise (lifted f (d-k))) (lifted g (d+1-k)) =
    weight U.card (d+1) k * degreePair U k f g := by
  rw [step_avg hg _ hk hd,harmonic_pair hg f hk hd.le,weight_step hk hd,mul_assoc]

def average (U : Finset α) (d : ℕ) (f : Arr α) : ℝ :=
  (∑ S ∈ U.powersetCard d, f S) / (U.card.choose d : ℝ)

theorem average_rise (f : Arr α) (hd : d < U.card) :
    average U (d+1) (rise f) = average U d f := by
  have h : pairing U (d+1) (rise f) (fun _ => 1) =
      ((U.card:ℝ)-d)*(∑ S ∈ U.powersetCard d, f S) / ((d:ℝ)+1) := by
    rw [raise_adjoint,pairing,mul_sum]
    congr 1
    apply sum_congr rfl
    intro S hs
    obtain ⟨hsu,hc⟩ := mem_powersetCard.mp hs
    simp only [lower,sum_const,nsmul_eq_mul,card_sdiff_of_subset hsu,hc,
      Nat.cast_sub hd.le,mul_one,mul_comm]
  simp only [pairing,mul_one] at h
  have hbin : ((U.card.choose (d+1)):ℝ)*((d:ℝ)+1) =
      (U.card.choose d:ℝ)*((U.card:ℝ)-d) := by
    have t := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_succ_right_eq U.card d)
    simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_sub hd.le] using t
  have hv : 0 < (U.card:ℝ)-d := sub_pos.mpr (by exact_mod_cast hd)
  have hd1 : 0 < (d:ℝ)+1 := by positivity
  rw [average,average,h,(eq_div_iff hd1.ne').mpr hbin]
  field_simp

theorem average_lifted (f : Arr α) (h : d+t ≤ U.card) :
    average U (d+t) (lifted f t) = average U d f := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [show lifted f (t+1)=rise (lifted f t) from rfl,
      show d+t.succ=d+t+1 from rfl,average_rise (d:=d+t) _ h,ih (by omega)]

/-- The iterated one-step lifts agree with the uniform average over
all subsets of the prescribed size. -/
theorem lift_value (f : Arr α) (h : S.card = d+t) :
    lifted f t S = average S d f := by
  rw [← average_lifted f (le_of_eq h.symm),←h]
  have hs : S.powersetCard S.card = {S} := by
    ext A
    rw [mem_powersetCard, mem_singleton]
    constructor
    · exact fun ht => eq_of_subset_of_card_le ht.1 ht.2.ge
    · rintro rfl
      exact ⟨Subset.rfl,rfl⟩
  simp [average,hs]

theorem lifted_add (f : Arr α) (a b : ℕ) :
    lifted (lifted f a) b = lifted f (a+b) := by
  induction b with
  | zero => rfl
  | succ b ih =>
    change rise (lifted (lifted f a) b) = rise (lifted f (a+b))
    rw [ih]

theorem average_lift_value (f : Arr α) (hk : k ≤ d) (hd : d ≤ S.card) :
    average S d (lifted f (d-k)) = lifted f (S.card-k) S := by
  rw [← lift_value _ (show S.card=d+(S.card-d) by omega),lifted_add,
    show d-k+(S.card-d)=S.card-k by omega]

omit [DecidableEq α] in
theorem sum_as_average (f : Arr α) (S : Finset α) (d : ℕ) :
    (∑ T ∈ S.powersetCard d, f T) = (S.card.choose d:ℝ) * average S d f := by
  by_cases h : d ≤ S.card
  · have hp : 0 < (S.card.choose d:ℝ) := by exact_mod_cast Nat.choose_pos h
    rw [average,mul_div_cancel₀ _ hp.ne']
  · have hz := Nat.choose_eq_zero_of_lt (lt_of_not_ge h)
    have hs : S.powersetCard d = ∅ := card_eq_zero.mp (by rw [card_powersetCard,hz])
    rw [hs,sum_empty,hz,Nat.cast_zero,zero_mul]

theorem average_insert {i : α} (hi : i ∉ S) (f : Arr α) (hk : k ≤ S.card) :
    ((S.card:ℝ)+1) * average (insert i S) (k+1) f =
    ((S.card:ℝ)-k) * average S (k+1) f +
      ((k:ℝ)+1) * average S k (fun V => f (insert i V)) := by
  have hdis : Disjoint (S.powersetCard (k+1)) ((S.powersetCard k).image (insert i)) := by
    rw [disjoint_left]
    intro V hv h
    obtain ⟨W,_,rfl⟩ := mem_image.mp h
    exact hi ((mem_powersetCard.mp hv).1 (mem_insert_self _ _))
  have hinj : Set.InjOn (insert i : Finset α → Finset α) (↑(S.powersetCard k) : Set (Finset α)) := by
    intro V hv W hw he
    have h1 : i ∉ V := fun hm => hi ((mem_powersetCard.mp hv).1 hm)
    have h2 : i ∉ W := fun hm => hi ((mem_powersetCard.mp hw).1 hm)
    simpa only [erase_insert h1,erase_insert h2] using congrArg (fun T => T.erase i) he
  have hsum : (∑ T ∈ (insert i S).powersetCard (k+1), f T) =
      (∑ T ∈ S.powersetCard (k+1), f T) + ∑ T ∈ S.powersetCard k, f (insert i T) := by
    rw [powersetCard_succ_insert hi,sum_union hdis,sum_image hinj]
  rw [sum_as_average,sum_as_average,sum_as_average,card_insert_of_notMem hi] at hsum
  have hleft : ((S.card+1).choose (k+1):ℝ)*((S.card:ℝ)-k) =
      ((S.card:ℝ)+1)*(S.card.choose (k+1):ℝ) := by
    have h := Nat.choose_mul_succ_eq S.card (k+1)
    rw [show S.card+1-(k+1)=S.card-k by omega,mul_comm] at h
    have t := congrArg (Nat.cast : ℕ → ℝ) h.symm
    simpa only [Nat.cast_mul,Nat.cast_sub hk,Nat.cast_add,Nat.cast_one] using t
  have hright : ((S.card+1).choose (k+1):ℝ)*((k:ℝ)+1) =
      ((S.card:ℝ)+1)*(S.card.choose k:ℝ) := by
    have t := congrArg (Nat.cast : ℕ → ℝ) (Nat.add_one_mul_choose_eq S.card k).symm
    simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one] using t
  have hp : 0 < ((S.card+1).choose (k+1):ℝ) := by
    exact_mod_cast Nat.choose_pos (show k+1 ≤ S.card+1 by omega)
  apply mul_left_cancel₀ hp.ne'
  rw [mul_add,←mul_assoc,←mul_assoc,←mul_assoc,hleft,hright]
  rw [mul_comm _ ((S.card:ℝ)+1),mul_assoc,hsum,mul_add]
  ring

def incoming (U : Finset α) (r : ℕ) (f : Arr α) (S : Finset α) : ℝ :=
  (∑ i ∈ U \ S, average S r (fun V => f (insert i V))) / ((U.card:ℝ)-S.card)

theorem incoming_sum {r : ℕ} (g : Arr α) (hk : k ≤ r+1) (hr : r ≤ S.card)
    (hs : S ⊆ U) :
    ((S.card:ℝ)+1) * lower U (lifted g (S.card+1-k)) S =
    ((U.card:ℝ)-S.card) * (((S.card:ℝ)-r)*lifted g (S.card-k) S) +
      ((r:ℝ)+1)*(∑ i ∈ U \ S,
        average S r (fun V => lifted g (r+1-k) (insert i V))) := by
  have hone : ∀ i ∈ U \ S,
      ((S.card:ℝ)+1) * lifted g (S.card+1-k) (insert i S) =
      ((S.card:ℝ)-r)*lifted g (S.card-k) S +
        ((r:ℝ)+1)*average S r (fun V => lifted g (r+1-k) (insert i V)) := by
    intro i hi
    have hn := (mem_sdiff.mp hi).2
    have hv : r+1 ≤ (insert i S).card := by rw [card_insert_of_notMem hn]; omega
    have e := average_insert hn (lifted g (r+1-k)) hr
    rw [average_lift_value _ hk hv, card_insert_of_notMem hn] at e
    rcases eq_or_lt_of_le hr with h | h
    · simpa only [h, sub_self,zero_mul,zero_add] using e
    · rw [average_lift_value _ hk h] at e
      exact e
  rw [lower,mul_sum,sum_congr rfl hone,sum_add_distrib,sum_const,nsmul_eq_mul,
    card_sdiff_of_subset hs,Nat.cast_sub (card_le_card hs),mul_sum]

/-- Conditional mean over a new label and an old r-set. The support
has r+1 free labels. The old layer is allowed to have exactly r labels. -/
theorem incoming_lifted {r : ℕ} {g : Arr α} (hg : Harmonic U k g)
    (hk : k ≤ r+1) (hr : r ≤ S.card) (hc : k ≤ S.card)
    (hs : S ⊆ U) (hd : S.card < U.card) :
    incoming U r (lifted g (r+1-k)) S =
    (1-(k:ℝ)*(U.card-k+1)/(((r:ℝ)+1)*(U.card-S.card:ℝ))) *
      lifted g (S.card-k) S := by
  have h := incoming_sum g hk hr hs
  rw [show S.card+1-k=S.card-k+1 by omega,
    lower_lifted hg hs (show S.card=k+(S.card-k) by omega)] at h
  have hn : (S.card:ℝ)+1 ≠ 0 := by positivity
  have hp : (r:ℝ)+1 ≠ 0 := by positivity
  have hu : ((U.card:ℝ)-S.card) ≠ 0 := (sub_pos.mpr (by exact_mod_cast hd)).ne'
  rw [←mul_assoc,mul_div_cancel₀ _ hn] at h
  rw [incoming]
  field_simp
  linear_combination -h

theorem incoming_top {r : ℕ} {g : Arr α} (hg : Harmonic U (r+1) g)
    (hs : S ⊆ U) (hd : S.card = r) : incoming U r g S = 0 := by
  have h : S.powersetCard r = {S} := by
    ext A
    rw [mem_powersetCard,mem_singleton]
    constructor
    · intro t
      exact eq_of_subset_of_card_le t.1 (by omega)
    · rintro rfl
      exact ⟨Subset.rfl,hd⟩
  have hz := hg S hs (by omega)
  simp only [incoming,average,h,sum_singleton,hd,Nat.choose_self,Nat.cast_one,div_one]
  rw [show (∑ i ∈ U \ S, g (insert i S)) = 0 from hz,zero_div]

/-- The diagonal inner product in the incoming-support cost. -/
theorem incoming_pair {r : ℕ} {g : Arr α} (hg : Harmonic U k g) (f : Arr α)
    (hk : k ≤ r+1) (hr : r ≤ d) (hc : k ≤ d) (hd : d < U.card) :
    avgPair U d (lifted f (d-k)) (incoming U r (lifted g (r+1-k))) =
      (1-(k:ℝ)*(U.card-k+1)/(((r:ℝ)+1)*(U.card-d:ℝ))) *
      (weight U.card d k * degreePair U k f g) := by
  rw [← harmonic_pair hg f hc hd.le,avgPair,avgPair,←mul_div_assoc]
  congr 1
  rw [pairing,pairing,mul_sum]
  apply sum_congr rfl
  intro S hS
  obtain ⟨hs,hd'⟩ := mem_powersetCard.mp hS
  rw [incoming_lifted hg hk (by omega) (by omega) hs (by omega),hd']
  ring

/-- Orthogonal expansion of a full inner product. -/
theorem parseval {f g : Arr α} (hd : d ≤ U.card)
    {a b : ℕ → Arr α}
    (ha : ∀ k ≤ d, Harmonic U k (a k))
    (hb : ∀ k ≤ d, Harmonic U k (b k))
    (hf : ∀ S ∈ U.powersetCard d, f S = ∑ k ∈ range (d+1), lifted (a k) (d-k) S)
    (hg : ∀ S ∈ U.powersetCard d, g S = ∑ k ∈ range (d+1), lifted (b k) (d-k) S) :
    avgPair U d f g =
      ∑ k ∈ range (d+1), weight U.card d k * degreePair U k (a k) (b k) := by
  have hs : ∀ k ∈ range (d+1),
      pairing U d (lifted (a k) (d-k)) g =
      pairing U d (lifted (a k) (d-k)) (lifted (b k) (d-k)) := by
    intro k hk
    have he : pairing U d (lifted (a k) (d-k)) g = ∑ l ∈ range (d+1),
        pairing U d (lifted (a k) (d-k)) (lifted (b l) (d-l)) := by
      simp only [pairing]
      rw [sum_comm (s := range (d+1))]
      exact sum_congr rfl fun S hS => by rw [hg S hS,mul_sum]
    rw [he]
    apply sum_eq_single_of_mem k hk
    intro l hl hne
    have hu := Nat.le_of_lt_succ (mem_range.mp hk)
    have hv := Nat.le_of_lt_succ (mem_range.mp hl)
    rcases lt_or_gt_of_ne hne with h | h
    · rw [pairing_comm]
      exact orthogonal (ha k hu) _ h hu
    · exact orthogonal (hb l hv) _ h hv
  have he : pairing U d f g =
      ∑ k ∈ range (d+1), pairing U d (lifted (a k) (d-k)) g := by
    simp only [pairing]
    rw [sum_comm (s := range (d+1))]
    exact sum_congr rfl fun S hS => by rw [hf S hS,sum_mul]
  rw [avgPair,he,sum_congr rfl hs,div_eq_mul_inv,sum_mul]
  apply sum_congr rfl
  intro k hk
  have hv := Nat.le_of_lt_succ (mem_range.mp hk)
  rw [← div_eq_mul_inv]
  exact harmonic_pair (hb k hv) (a k) hv hd

end PrimePairSieve.Sparse.Packing.Slice

#print axioms PrimePairSieve.Sparse.Packing.Slice.decomposition
#print axioms PrimePairSieve.Sparse.Packing.Slice.orthogonal
#print axioms PrimePairSieve.Sparse.Packing.Slice.parseval
#print axioms PrimePairSieve.Sparse.Packing.Slice.nested_pair
#print axioms PrimePairSieve.Sparse.Packing.Slice.lift_value
#print axioms PrimePairSieve.Sparse.Packing.Slice.incoming_lifted
#print axioms PrimePairSieve.Sparse.Packing.Slice.incoming_top
#print axioms PrimePairSieve.Sparse.Packing.Slice.incoming_pair
