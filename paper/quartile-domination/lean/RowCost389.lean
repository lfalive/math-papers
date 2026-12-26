import Places389

/-! Paying all positions of a row, including blocked positions. -/
open Finset SimpleGraph
namespace WoW389.Anchor
noncomputable section
open Pri Pri.Arith WoW389.Tree
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable (X : Finset V) (v : V)

def addOn (u : V) := inc (mark X v) (levelK G X v) (cnt G u X)
def bonus (C : Finset V) := ∑ u ∈ observe G X v C, addOn G X v u
def okPos := (places G X v).filter fun u => part G X u ∈ move G X

def contact (u : V) := chi (mark X v) (nonmate G X v) (cnt G u X)
def chargeV := if v ∈ needed G X then (view G X v).total (code G X) else 0

theorem moving_point {u : V} (hu : u ∈ okPos G X v) : 2 ≤ cnt G u X := by
  obtain ⟨hp,hm⟩ := mem_filter.mp hu
  exact (mem_filter.mp ((move_mem G X hm).2.2.2
    (part_self G X (mem_filter.mp (places_sub G X v hp)).1))).2

theorem single_pay {C : Finset V} (hc : C ∈ copies G X v 1) :
    ∃ h, 2 ≤ h ∧ (code G X C = 0 ∨ code G X C = tag h) ∧
      inc (mark X v) (levelK G X v) h ≤ bonus G X v C := by
  obtain ⟨hm,_,h1⟩ := mem_filter.mp hc
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < (observe G X v C).card by omega)
  have hs := observe_sub G X v hm hu
  have hh := (mem_filter.mp ((move_mem G X hm).2.2.2 hs)).2
  refine ⟨cnt G u X,hh,?_,single_le_sum (f := addOn G X v) (fun _ _ => Nat.zero_le _) hu⟩
  by_cases he : C.card=1
  · exact Or.inr (move_single G X hm he hs)
  exact Or.inl (by simp [code,he])

theorem total_paid (hv : 2 ≤ nonmate G X v) :
    chargeV G X v + discount (levelK G X v) (rbit G X v) +
      (blocked G X v).card * neg (mark X v) (levelK G X v) ≤
    b (mark X v) (levelK G X v) + ∑ u ∈ okPos G X v, addOn G X v u := by
  by_cases hn : v ∈ needed G X
  · have e := (view G X v).total_bound (valid_view G X v hn) (code G X) (bonus G X v)
      (fun _ hc => own_code G X v hn hc) (fun _ hc => double_code G X v hc)
      (fun _ hc => single_pay G X v hc)
    rw [chargeV,ite_eq_left hn]
    apply e.trans
    apply Nat.add_le_add_left
    have he : ∑ C ∈ move G X, bonus G X v C = ∑ u ∈ okPos G X v, addOn G X v u := by
      unfold bonus observe okPos
      rw [sum_fiberwise_eq_sum_filter]
    rw [← he]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
  · have hh : 2 ≤ levelK G X v ∧ levelK G X v ≤ 8 := ⟨le_min hv (by decide),min_le_right _ _⟩
    have hb : (blocked G X v).card ≤ levelK G X v + 1 - mark X v := by
      rw [← tally G X v hv,← places_card]
      exact card_le_card (filter_subset _ _)
    have e := profile_ok (p:=0) (L:=levelK G X v+1-mark X v-(blocked G X v).card)
      (B:=(blocked G X v).card) (marked X v) hh (rbit_le G X v)
      (Nat.zero_le _) (by omega)
    rw [chargeV,ite_eq_right hn]
    simp only [witnessRow] at e
    omega

theorem pay_places (hv : 2 ≤ nonmate G X v) :
    (chargeV G X v:ℤ) + discount (levelK G X v) (rbit G X v) ≤
      (b (mark X v) (levelK G X v):ℤ) + ∑ u ∈ places G X v, contact G X v u := by
  let z := neg (mark X v) (levelK G X v)
  have hf : ∀ u ∈ blocked G X v, -(z:ℤ) ≤ contact G X v u := by
    intro u _
    rw [contact,← clip_chi]
    by_cases h : cnt G u X ≤ 1
    · exact (only_low (le_min hv (by decide)) h).ge
    rw [high_inc (le_min hv (by decide)) (by omega)]
    omega
  have he : ∀ u ∈ okPos G X v, contact G X v u = (addOn G X v u:ℤ) := by
    intro u hu
    rw [contact,← clip_chi,high_inc (le_min hv (by decide)) (moving_point G X v hu)]; rfl
  have e : ∑ u ∈ places G X v, contact G X v u =
      ∑ u ∈ okPos G X v, contact G X v u + ∑ u ∈ blocked G X v, contact G X v u :=
    (sum_filter_add_sum_filter_not (places G X v) _ _).symm
  have hb := sum_le_sum hf
  rw [sum_const,nsmul_eq_mul,mul_neg,← Int.natCast_mul] at hb
  have hc := Int.ofNat_le.mpr (total_paid G X v hv)
  rw [e,sum_congr rfl he,← Nat.cast_sum]
  unfold z at hb
  omega

theorem pay_row (hv : v ∈ WoW389.Tree.rows G X) :
    (chargeV G X v:ℤ) + discount (nonmate G X v) (rbit G X v) ≤
      (b (mark X v) (nonmate G X v):ℤ) + ∑ u ∈ ends G X v, contact G X v u := by
  have hn := (row_iff G X v).mp hv
  have he := pay_places G X v hn
  unfold levelK at he
  rw [b_cap] at he
  by_cases h : nonmate G X v ≤ 8
  · have hm : places G X v = ends G X v := by
      apply eq_of_subset_of_card_le (places_sub G X v)
      rw [places_card,tally G X v hn,levelK,min_eq_left h]
      change cnt G v X ≤ _
      have := marked X v
      unfold nonmate at *
      omega
    rwa [hm,min_eq_left h] at he
  · have hh : ∀ u, contact G X v u = 0 := fun _ => saturated (by omega)
    have h1 : rebate (min (nonmate G X v) 8) = rebate (nonmate G X v) := by
      unfold rebate
      split_ifs <;> omega
    simpa only [discount,h1,hh,sum_const_zero] using he

#print axioms pay_row
end
end WoW389.Anchor
