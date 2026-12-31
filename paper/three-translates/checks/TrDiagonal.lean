import TrExact
import TrWindows

/-! Accounting for the diagonal when rounding the fractional shift measure. -/
namespace ThreeWindows
open Finset
noncomputable section

theorem self_overlap (B : Finset ℕ) (a : ℕ) : overlap B a a = B.card := by
  unfold overlap
  apply congrArg Nat.cast
  exact card_bij' (fun z _ => z.1) (fun x _ => (x,x))
    (fun _ h => (mem_product.mp (mem_filter.mp h).1).1)
    (fun _ h => mem_filter.mpr ⟨mem_product.mpr ⟨h,h⟩,rfl⟩)
    (by rintro ⟨x,y⟩ h; simp only [mem_filter, Nat.add_right_cancel_iff] at h; simp [h.2])
    (fun _ _ => rfl)

variable {s B : Finset ℕ} {m k : ℕ} {L : ℝ}

theorem take_set_diagonal (h : ∀ u ∈ B, ∀ a ∈ s, u+a < m)
    (w : ℕ → ℝ) (hl : 0 < L) (hw : ∀ i ∈ s, 0 ≤ w i ∧ w i ≤ L)
    (ht : ∑ i ∈ s, w i = (k:ℝ)*L) :
    ∃ A ⊆ s, A.card = k ∧ L^2 * cost B A + (∑ i ∈ s, w i ^ 2) * B.card ≤
      energy m (load B s w) := by
  let q := fun a b => if a=b then 0 else overlap B a b
  have hs : ∀ a b, q a b = q b a := by
    intro a b
    unfold q
    rw [overlap_symm B a b]
    by_cases e : a = b
    · subst b; rfl
    simp [e,Ne.symm e]
  have hd : ∀ a, q a a = 0 := fun a => ite_eq_left rfl
  have hq : ∀ a b, 0 ≤ q a b := by
    intro a b
    unfold q
    split
    · exact le_rfl
    exact Nat.cast_nonneg _
  obtain ⟨A,ha,hk,hc⟩ := Swap.round hs hd hq hl hw ht
  have he : cost B A = ∑ a ∈ A, ∑ b ∈ A.erase a, q a b := by
    refine sum_congr rfl fun a _ => sum_congr rfl fun b hb => ?_
    exact (ite_eq_right (ne_of_mem_erase hb).symm).symm
  refine ⟨A,ha,hk,?_⟩
  rw [he, ← bill_eq h]
  apply (add_le_add_left hc _).trans_eq
  unfold Swap.bill Swap.rate
  rw [sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  have hr : (∑ j ∈ s, w j * q i j) + w i * B.card =
      ∑ j ∈ s, w j * overlap B i j := by
    have hd' : ∑ j ∈ s, (if i=j then w i * (B.card:ℝ) else 0) = w i * B.card := by
      simp [hi]
    rw [←hd',←sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    by_cases e : i=j
    · subst j; simp [hd,self_overlap]
    simp [q,e]
  rw [←hr]
  ring

theorem triple_box {t u T : ℕ} (ht : t ≤ T) (hu : u ≤ t) (W : ℕ) :
    (∀ i ∈ range (W+T), 0 ≤ triple (box W) t u i ∧ triple (box W) t u i ≤ 6) ∧
    (∑ i ∈ range (W+T), triple (box W) t u i) = W*(6:ℝ) ∧
    14*(W:ℝ) ≤ ∑ i ∈ range (W+T), triple (box W) t u i ^ 2 := by
  have h0 : ∑ x ∈ range (W+T), box W x = (W:ℝ) := by
    simpa only [moved,Nat.zero_le,ite_true,Nat.sub_zero] using box_sum (Nat.zero_le T) W
  refine ⟨?_,?_,?_⟩
  · intro i _
    unfold triple moved box
    split_ifs <;> norm_num
  · simp only [triple,sum_add_distrib,←mul_sum,h0,box_sum ht,box_sum (hu.trans ht)]
    ring
  have step (i : ℕ) : 4*box W i + moved (box W) u i + 9*moved (box W) t i ≤
      triple (box W) t u i ^ 2 := by
    unfold triple moved box
    split_ifs <;> norm_num
  have h := sum_le_sum (s := range (W+T)) fun i _ => step i
  simp only [sum_add_distrib,←mul_sum,h0,box_sum ht,box_sum (hu.trans ht)] at h
  linarith only [h]

theorem load_triple (B : Finset ℕ) (W : ℕ) {t u T : ℕ} (ht : t ≤ T) (hu : u ≤ t) :
    load B (range (W+T)) (triple (box W) t u) = triple (profile B W) t u := by
  funext x
  have z : load B (range (W+T)) (box W) x = profile B W x := by
    have hh (f : ℕ → ℝ) : moved f 0 = f := by funext a; simp [moved]
    simpa only [hh] using load_moved B W (Nat.zero_le T) x
  have eq : load B (range (W+T)) (triple (box W) t u) x =
      2 * load B (range (W+T)) (box W) x +
      load B (range (W+T)) (moved (box W) u) x +
      3 * load B (range (W+T)) (moved (box W) t) x := by
    simp only [load,triple,add_mul,mul_assoc,sum_add_distrib,←mul_sum]
  rw [eq,z,load_moved B W ht,load_moved B W (hu.trans ht)]
  rfl

end
end ThreeWindows

#print axioms ThreeWindows.self_overlap
#print axioms ThreeWindows.take_set_diagonal
#print axioms ThreeWindows.triple_box
#print axioms ThreeWindows.load_triple
