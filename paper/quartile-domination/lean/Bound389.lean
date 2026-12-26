import Fan389
open Finset
namespace WoW389.Pack
variable {X Y : Type} [DecidableEq X] [DecidableEq Y]
variable {J : Finset X} {P D : Finset Y} {N : Y → Finset X} {k b : ℕ}

variable (m : Largest P D N)
include m

theorem Largest.bound (hk : ∀ x, (meet P N x).card ≤ k) :
    2*P.card ≤ 3*k*D.card := by
  classical
  let H := D.biUnion (fans P D N)
  have hs : H ⊆ P := by
    intro v hv
    obtain ⟨e,_,he⟩ := mem_biUnion.mp hv
    exact (mem_filter.mp he).1
  have hu : H.card ≤ D.card*k := by
    apply card_biUnion_le.trans
    simpa only [sum_const,smul_eq_mul] using sum_le_sum
      (s := D) (f := fun e => (fans P D N e).card) (g := fun _ => k)
      (fun _ he => m.fan_bound hk he)
  have ht : ∀ e ∈ P, 2 ≤ (N e ∩ reached D N).card + (if e ∈ H then 1 else 0 : ℕ) := by
    intro e he
    obtain ⟨x,hx,hxr⟩ := m.touch he
    by_cases h : N e ⊆ reached D N
    · rw [inter_eq_left.mpr h,m.pairs _ he]; omega
    obtain ⟨u,hu,hnu⟩ := not_subset.mp h
    have hn : x ≠ u := fun he => hnu (he ▸ hxr)
    have heq : N e = {x,u} := (eq_of_subset_of_card_le
      (insert_subset hx (singleton_subset_iff.mpr hu))
      (by rw [card_pair hn,m.pairs _ he])).symm
    have hm : e ∈ H := by
      obtain ⟨f,hf,hxf⟩ := mem_biUnion.mp hxr
      exact mem_biUnion.mpr ⟨f,hf,mem_filter.mpr ⟨he,x,hxf,u,hnu,heq⟩⟩
    have hz : 0 < (N e ∩ reached D N).card := card_pos.mpr ⟨x,mem_inter.mpr ⟨hx,hxr⟩⟩
    rw [ite_eq_left hm]
    omega
  have hl := sum_le_sum ht
  rw [sum_const,smul_eq_mul,sum_add_distrib,← sum_filter,sum_const,smul_eq_mul,mul_one,
    show P.filter (fun e => e ∈ H) = H by ext; simp; exact fun h => hs h] at hl
  have hb : volume P (reached D N) N ≤ 2*D.card*k := by
    rw [flip_volume,← m.size]
    exact (sum_le_sum fun x _ => hk x).trans (by simp)
  unfold volume at hb
  rw [mul_comm _ 2] at hl
  calc
    _ ≤ 2*D.card*k + D.card*k := hl.trans (Nat.add_le_add hb hu)
    _ = _ := by ring

end WoW389.Pack
#print axioms WoW389.Pack.Largest.bound
