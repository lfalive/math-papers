import CardCost389
open Finset SimpleGraph
namespace WoW389.Fixed

def full (n l k m a : ℕ) :=
  n.choose (l+1)*((3*k-2)*(l+1)+2*n) +
  3*k*(a*(n-1).choose (l+1)) +
  m*∑ d ∈ Ico 3 n, fee n l k d

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem low_sum (l : ℕ) :
    (∑ S ∈ powersetCard (l+1) univ, (low G \ S).card) ≤
      (low G).card * (Fintype.card V - 1).choose (l+1) := by
  have e : ∀ S, low G \ S = (low G).filter fun v => v ∉ S := by
    intro S
    ext v
    simp
  simp_rw [e,card_filter]
  rw [sum_comm,← smul_eq_mul,← sum_const]
  refine sum_le_sum fun v _ => ?_
  rw [← card_filter]
  have h : ((powersetCard (l+1) univ).filter fun s : Finset V => v ∉ s) ⊆
      powersetCard (l+1) (univ.erase v) := by
    intro s hs
    obtain ⟨h,ha⟩ := mem_filter.mp hs
    exact mem_powersetCard.mpr ⟨fun w hw => mem_erase.mpr
      ⟨fun e => ha (e ▸ hw),mem_univ _⟩,(mem_powersetCard.mp h).2⟩
  simpa only [card_powersetCard,card_erase_of_mem (mem_univ v),card_univ] using card_le_card h

theorem high_sum (l k : ℕ) (hk : 0 < k) :
    (∑ S ∈ powersetCard (l+1) univ, ∑ v, toll G k S v) ≤
    mult G * ∑ d ∈ Ico 3 (Fintype.card V), fee (Fintype.card V) l k d := by
  let A := (low G)ᶜ
  let f := fun v => ∑ S ∈ powersetCard (l+1) univ, toll G k S v
  rw [sum_comm,← sum_add_sum_compl (low G) f]
  have he : ∑ v ∈ low G, f v = 0 := by
    refine sum_eq_zero fun v hv => sum_eq_zero fun S _ => ?_
    have h : ¬3 ≤ G.degree v := by
      have := (mem_filter.mp hv).2
      omega
    simp [toll,zeroRows,oneRows,h]
  rw [he,zero_add]
  have hr : ∀ v ∈ A, G.degree v ∈ Ico 3 (Fintype.card V) := by
    intro v hv
    have e : ¬ G.degree v ≤ 2 := by simpa [A,low] using hv
    exact mem_Ico.mpr ⟨by omega,degree_lt_card_verts _⟩
  have h2 : (∑ v ∈ A, f v) ≤ ∑ v ∈ A, fee (Fintype.card V) l k (G.degree v) :=
    sum_le_sum fun v hv => high_count G v l k hk (mem_Ico.mp (hr v hv)).1
  refine h2.trans ?_
  rw [← sum_fiberwise_of_maps_to' hr (fee (Fintype.card V) l k),mul_sum]
  refine sum_le_sum fun d _ => ?_
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ ((card_le_card
    (filter_subset_filter _ (subset_univ A))).trans (freq_le G d))

theorem priced (l k : ℕ) (hk : 0 < k) :
    (Fintype.card V).choose (l+1) * (3*k*gamma G) ≤
    full (Fintype.card V) l k (mult G) (low G).card := by
  let S := powersetCard (l+1) (univ : Finset V)
  have hS : S.card = (Fintype.card V).choose (l+1) := by simp [S]
  have h := sum_le_sum (s := S) (f := fun _ => 3*k*gamma G)
    (g := fun s => (3*k-2)*(l+1)+2*Fintype.card V + 3*k*(low G \ s).card + ∑ v, toll G k s v)
    (fun s hs => by simpa only [(mem_powersetCard.mp hs).2] using pay G s hk)
  rw [sum_add_distrib,sum_add_distrib,sum_const,sum_const,smul_eq_mul,smul_eq_mul,hS,← mul_sum] at h
  exact le_trans h (Nat.add_le_add (Nat.add_le_add_left
    (Nat.mul_le_mul_left _ (low_sum G l)) _) (high_sum G l k hk))

end WoW389.Fixed
#print axioms WoW389.Fixed.priced
