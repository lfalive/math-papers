import TripleFiberParity

namespace OddProjectionResearch
open Finset
noncomputable section

/-- For a nonempty fiber, the parity correction to the unordered-pair
count is one precisely at sizes 3 and 0 modulo 4. -/
theorem fiber_pair_residue (n c : ℕ) (hc : 2 * c + n = n ^ 2) :
    (n + (if n % 4 = 3 ∨ n % 4 = 0 then 1 else 0)) % 2 = (1 + c) % 2 := by
  have h : (2 * c + n) % 4 = (n % 4 * (n % 4)) % 4 := by
    rw [hc, pow_two]
    exact Nat.mul_mod n n 4
  have hr : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases hr with e|e|e|e <;> rw [e] at h ⊢ <;> norm_num at h ⊢ <;> omega

/-- Values where replacing the loss of levels by the number of pairs
requires a correction modulo two. -/
def corrections {α β : Type*} [DecidableEq β] (S : Finset α) (f : α → β) : Finset β :=
  (S.image f).filter fun y =>
    let n := (S.filter fun x => f x = y).card
    n % 4 = 3 ∨ n % 4 = 0

/-- No restriction on the sizes of fibers. The key need only separate
the elements of each individual fiber. -/
theorem pair_fiber_mod_four {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S : Finset α) (f : α → β) (key : α → ℝ)
    (hinj : ∀ x ∈ S, ∀ y ∈ S, f x = f y → key x = key y → x = y) :
    (S.card + (corrections S f).card) % 2 =
    ((S.image f).card +
      ((S.product S).filter fun z => f z.1 = f z.2 ∧ key z.1 < key z.2).card) % 2 := by
  classical
  let T := S.image f
  let C := (S.product S).filter fun z => f z.1 = f z.2 ∧ key z.1 < key z.2
  let F (y : β) := S.filter fun x => f x = y
  let G (y : β) := C.filter fun z => f z.1 = y
  let corr (y : β) := (F y).card % 4 = 3 ∨ (F y).card % 4 = 0
  have hS : S.card = ∑ y ∈ T, (F y).card :=
    card_eq_sum_card_fiberwise fun x hx => mem_image.mpr ⟨x, hx, rfl⟩
  have hC : C.card = ∑ y ∈ T, (G y).card :=
    card_eq_sum_card_fiberwise fun xy hxy =>
      mem_image.mpr ⟨xy.1, (mem_product.mp (mem_filter.mp hxy).1).1, rfl⟩
  have hG (y : β) : G y = ((F y).product (F y)).filter (fun z => key z.1 < key z.2) := by
    ext ⟨x,z⟩
    constructor
    · intro h
      have H := mem_filter.mp h
      have Hc := mem_filter.mp H.1
      have Hs := mem_product.mp Hc.1
      exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨Hs.1,H.2⟩,
        mem_filter.mpr ⟨Hs.2,Hc.2.1.symm.trans H.2⟩⟩,Hc.2.2⟩
    · intro h
      have H := mem_filter.mp h
      have Hs := mem_product.mp H.1
      have Hx := mem_filter.mp Hs.1
      have Hz := mem_filter.mp Hs.2
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨Hx.1,Hz.1⟩,
        Hx.2.trans Hz.2.symm,H.2⟩,Hx.2⟩
  have h : (∑ y ∈ T, ((F y).card + if corr y then 1 else 0)) % 2 =
      (∑ y ∈ T, (1 + (G y).card)) % 2 := by
    rw [sum_nat_mod, sum_nat_mod T 2 (fun y => 1 + (G y).card)]
    apply congrArg (· % 2)
    apply sum_congr rfl
    intro y _
    have hk : Set.InjOn key (F y : Set α) := by
      intro x hx z hz H
      obtain ⟨h1,h2⟩ := mem_filter.mp (show x ∈ F y from hx)
      obtain ⟨h3,h4⟩ := mem_filter.mp (show z ∈ F y from hz)
      exact hinj x h1 z h3 (h2.trans h4.symm) H
    rw [hG]
    exact fiber_pair_residue _ _ (increasing_pairs_card (F y) key hk)
  rw [sum_add_distrib, sum_add_distrib, ← hS, ← hC, sum_boole] at h
  simp only [Nat.cast_id, sum_const, smul_eq_mul, mul_one] at h
  exact h

theorem three_of_correction {α β : Type*} [DecidableEq β] {S : Finset α}
    {f : α → β} {y : β} (hy : y ∈ corrections S f) :
    2 < (S.filter fun x => f x = y).card := by
  obtain ⟨hm,hr⟩ := mem_filter.mp hy
  obtain ⟨x,hx,he⟩ := mem_image.mp hm
  have hp := card_pos.mpr (show (S.filter fun x => f x = y).Nonempty from
    ⟨x,mem_filter.mpr ⟨hx,he⟩⟩)
  dsimp only at hr
  omega

#print axioms fiber_pair_residue
#print axioms pair_fiber_mod_four
#print axioms three_of_correction

end
end OddProjectionResearch
