import RowCost389
import Hold389

/-! Deterministic matching prices, before choosing a transversal of the matching. -/
open Finset SimpleGraph
namespace WoW389.Anchor
noncomputable section
open Pri Pri.Arith WoW389.Tree
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable (X : Finset V) (x : V)

def seedValue : ℤ :=
  expense (mark X x) (nonmate G X x) + ∑ y ∈ ends G X x, contact G X x y

theorem paid_link (he : x ∈ links G X) : seedValue G X x = edgeCost G X x := by
  obtain ⟨hx,hc⟩ := is_link G X he
  have h0 : mark X x = 0 := by simp [mark,hx]
  have h1 : nonmate G X x = 1 := by
    rw [nonmate,h0,show cnt G x X=2 from hc]
  unfold seedValue edgeCost
  simp only [contact,h0,h1,expense,one_ne_zero,↓reduceIte,chi,and_self,
    sum_sub_distrib,sum_const,hc,nsmul_eq_mul]
  push_cast
  ring

omit [Fintype V] in
theorem zero_contacts (h : nonmate G X x = 0 ∨ (mark X x = 1 ∧ nonmate G X x = 1)) :
    ∑ y ∈ ends G X x, contact G X x y = 0 := by
  apply sum_eq_zero
  intro y _
  have hh : mark X x = 0 ∨ mark X x = 1 := by have := marked X x; omega
  rw [contact,chi,ite_eq_right (by omega)]
  rcases h with e|⟨e,h'⟩
  · rcases hh with h|h <;> rw [h,e] <;>
      unfold inc neg <;> split_ifs <;> decide +kernel
  · rw [e,h']
    unfold inc neg
    split_ifs <;> decide +kernel

theorem per_vertex :
    (if x ∈ X then (S:ℤ) else 0) + (if x ∈ weak G X then (S:ℤ) else 0) +
    (if x ∈ links G X then (edgeCost G X x:ℤ) else 0) + chargeV G X x ≤
    seedValue G X x + (if x ∈ rich G X then (targetV G X x:ℤ) else 0) := by
  by_cases hr : x ∈ WoW389.Tree.rows G X
  · have hp := pay_row G X x hr
    have hn := (row_iff G X x).mp hr
    have hw : x ∉ weak G X := by
      intro h
      have := (mem_filter.mp h).2
      have := marked X x
      unfold nonmate at hn
      omega
    have he : x ∉ links G X := by
      intro h
      have h0 := (is_link G X h).1
      have := (mem_filter.mp h).2
      simp [nonmate,mark,h0,this] at hn
    rw [ite_eq_right hw,ite_eq_right he,seedValue]
    by_cases hx : x ∈ X
    · have h1 := expense_eq hn
      have h2 := tau_bounds hn
      have h3 : x ∈ rich G X := mem_filter.mpr ⟨hx,by rwa [nonmate_in G X x hx] at hn⟩
      have h4 : mark X x=1 := by simp [mark,hx]
      have h5 : rn G X x = rbit G X x := by simp [rbit,hx]
      have h6 : discount (nonmate G X x) (rbit G X x) ≤ goal (tag (nonmate G X x)) := by
        unfold discount
        split <;> omega
      rw [ite_eq_left hx,ite_eq_left h3,targetV,h5,earn,← nonmate_in G X x hx,h4]
      rw [h4] at hp
      omega
    · have h1 : x ∉ rich G X := fun h => hx (mem_filter.mp h).1
      have h2 : mark X x=0 := by simp [mark,hx]
      have h3 : expense 0 (nonmate G X x) = b 0 (nonmate G X x) := by
        simp [expense,b,show nonmate G X x≠0 by omega,show nonmate G X x≠1 by omega]
      rw [ite_eq_right hx,ite_eq_right h1,h2,h3]
      rw [h2] at hp
      omega
  · have h0 : chargeV G X x = 0 := by
      have h : x ∉ needed G X := fun h => hr (mem_filter.mp h).1
      simp [chargeV,h]
    have h1 : x ∉ rich G X := fun h => hr (mem_union_left _ h)
    rw [h0,ite_eq_right h1]
    by_cases hx : x ∈ X
    · have hr' : nonmate G X x ≤ 1 := by rw [row_iff] at hr; omega
      have hz : mark X x = 1 := by simp [mark,hx]
      have e := zero_contacts G X x (by omega)
      rw [seedValue,e,hz]
      rcases (show nonmate G X x = 0 ∨ nonmate G X x = 1 by omega) with h|h <;>
        simp [weak,links,hx,h,expense]
    · have hd : cnt G x X ≤ 2 := by
        rw [row_iff,nonmate,mark,ite_eq_right hx] at hr; omega
      rcases hd.eq_or_lt with h|h
      · have he : x ∈ links G X := mem_filter.mpr ⟨mem_compl.mpr hx,h⟩
        rw [paid_link G X x he,ite_eq_left he]
        simp [hx,weak,h]
      · have h0' : nonmate G X x=0 := by
          rw [nonmate,mark,ite_eq_right hx]; omega
        rw [seedValue,zero_contacts G X x (Or.inl h0'),h0']
        simp [expense,weak,links,hx,show cnt G x X ≤ 1 by omega,h.ne]

theorem marked_total :
    S * (X.card+(weak G X).card) + (∑ e ∈ links G X, (edgeCost G X e:ℤ)) +
        (∑ x ∈ needed G X, ((view G X x).total (code G X):ℤ)) ≤
      ∑ x, seedValue G X x + ∑ x ∈ rich G X, (targetV G X x:ℤ) := by
  have e := sum_le_sum (s := univ) (fun x _ => per_vertex G X x)
  unfold chargeV at e
  simp only [sum_add_distrib,Nat.cast_ite,Nat.cast_zero,← sum_filter] at e
  simp only [show ∀ A : Finset V, univ.filter (· ∈ A) = A by intro A; ext; simp,
    sum_const,nsmul_eq_mul] at e
  linarith only [e]

theorem seed_total : (S:ℤ)*gamma G ≤ ∑ x, seedValue G X x := by
  let R := fun x => (view G X x).row
  obtain ⟨W,hw,h,h1⟩ :=
    assign (code G X) R (needed G X) (A := move G X)
      (fun _ hv => view_size G X _ hv)
      (fun _ hv => (view G X _).row_bound (valid_view G X _ hv))
      (fun _ hv => (view G X _).attend (valid_view G X _ hv))
      (fun _ hc => code_range G X hc)
  have h2 := bound G (supported G X hw h)
  have h3 := (Nat.add_le_add_right h2 W.card).trans
    (final_card G X (hw.trans (filter_subset _ _)))
  have h4 := payment_all G X
  have h5 := marked_total G X
  have h6 : S * gamma G + S * W.card ≤ S * (X.card+(weak G X).card) := by
    rw [← mul_add]; exact Nat.mul_le_mul_left _ h3
  change ∑ C ∈ move G X, goal (code G X C) ≤
    S*W.card + ∑ x ∈ needed G X, (view G X x).total (code G X) at h1
  rw [← Nat.cast_sum,← Nat.cast_sum,← Nat.cast_sum,← Nat.cast_add] at h5
  omega

#print axioms seed_total
end
end WoW389.Anchor
