import Sparse389
open Finset
namespace WoW389.Pack
variable {X Y : Type} [DecidableEq X] [DecidableEq Y]
variable {J : Finset X} {P D : Finset Y} {N : Y → Finset X} {k b : ℕ}

variable {E : X → Finset Y}

theorem cover (h : hitsAll J E P) (hk : ∀ x ∈ J, (E x ∩ P).card ≤ k) :
    ∃ C ⊆ P, hitsAll J E C ∧ 2*volume J P E + 3*k*C.card ≤ 3*k*J.card + 2*P.card := by
  induction J using Finset.strongInductionOn with
  | _ J ih =>
    by_cases hp : ∀ v ∈ P, (meet J E v).card ≤ 2
    · exact sparse h hk hp
    push Not at hp
    obtain ⟨v,hv,hh⟩ := hp
    let H := meet J E v
    have hs : H ⊆ J := filter_subset _ _
    have hle : 3 ≤ H.card := hh
    have hsub : J \ H ⊆ J := sdiff_subset
    have hlt : J \ H ⊂ J := by
      refine ⟨hsub,?_⟩
      intro he
      obtain ⟨x,hx⟩ := card_pos.mp (show 0 < H.card by omega)
      exact (mem_sdiff.mp (he (hs hx))).2 hx
    obtain ⟨C,hc,hC,hb⟩ := ih (J \ H) hlt (fun x hx => h x (hsub hx))
      (fun x hx => hk x (hsub hx))
    refine ⟨insert v C,insert_subset hv hc,?_,?_⟩
    · intro x hx
      by_cases hr : x ∈ H
      · exact ⟨v,mem_insert_self _ _,(mem_filter.mp hr).2⟩
      · obtain ⟨w,hw,hwe⟩ := hC x (mem_sdiff.mpr ⟨hx,hr⟩)
        exact ⟨w,mem_insert_of_mem hw,hwe⟩
    · have he : volume (J \ H) P E + volume H P E = volume J P E :=
        sum_sdiff hs
      have hz : volume H P E ≤ H.card*k :=
        (sum_le_sum (s := H) (fun x hx => hk x (hs hx))).trans (by simp)
      have hh' := Nat.mul_le_mul_left k hle
      have hcc : (J \ H).card + H.card = J.card := by
        rw [card_sdiff_of_subset hs,Nat.sub_add_cancel (card_le_card hs)]
      have hci := Nat.mul_le_mul_left (3*k) (card_insert_le v C)
      have ha := congrArg (fun n => 3*k*n) hcc
      rw [mul_add] at ha
      rw [mul_add,mul_one] at hci
      rw [mul_comm H.card] at hz
      simp only [mul_assoc,mul_comm k (3 : ℕ)] at ha hb hci hh' ⊢
      omega

theorem clipped (h : hitsAll J E P) (hk : 0 < k) :
    ∃ C ⊆ P, hitsAll J E C ∧
      2*(∑ x ∈ J, min k (E x ∩ P).card) + 3*k*C.card ≤ 3*k*J.card + 2*P.card := by
  have hex : ∀ x, ∃ S ⊆ E x ∩ P, S.card = min k (E x ∩ P).card :=
    fun _ => exists_subset_card_eq (min_le_right _ _)
  choose F hf using hex
  have he : ∀ x, (F x ∩ P).card = min k (E x ∩ P).card := fun x => by
    rw [inter_eq_left.mpr ((hf x).1.trans inter_subset_right),(hf x).2]
  have hh : hitsAll J F P := by
    intro x hx
    obtain ⟨v,hv,hve⟩ := h x hx
    have ht : 0 < (F x).card := by
      rw [(hf x).2]
      exact lt_min hk (card_pos.mpr ⟨v,mem_inter.mpr ⟨hve,hv⟩⟩)
    obtain ⟨w,hw⟩ := card_pos.mp ht
    exact ⟨w,(mem_inter.mp ((hf x).1 hw)).2,hw⟩
  obtain ⟨C,hc,hC,hb⟩ := cover hh (k := k) (fun x _ => by rw [he]; exact min_le_left _ _)
  unfold volume at hb
  simp_rw [he] at hb
  refine ⟨C,hc,?_,hb⟩
  intro x hx
  obtain ⟨v,hv,hve⟩ := hC x hx
  exact ⟨v,hv,(mem_inter.mp ((hf x).1 hve)).1⟩

end WoW389.Pack
#print axioms WoW389.Pack.clipped
