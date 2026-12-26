import Digits389

/-! Evolution of the type of every neighbour after removing one vertex. -/
open Finset
namespace WoW389.Lottery.DP
noncomputable section
variable {V : Type} [DecidableEq V]

def tag (d b : ℕ) := if d=1 then (if b=1 then 0 else 1) else if d=2 then 2 else 5-b

def code (H : Net V) (A : Finset V) (b : V → ℕ) (u : V) :=
  tag (nbr H u ∩ A).card (b u)
def fit (H : Net V) (A : Finset V) (b : V → ℕ) :=
  ∀ u ∈ A, (nbr H u ∩ A).card + b u ≤ 2

theorem tag_ok {d b : ℕ} (h : d+b ≤ 2) :
    tag d b ≤ 5 ∧ damp (tag d b) = b ∧
    (tag d b ≤ 1 ↔ d = 1) ∧ (tag d b = 2 ↔ d = 2) ∧ (tag d b ≥ 3 ↔ d = 0) := by
  obtain rfl|rfl|rfl : d=0 ∨ d=1 ∨ d=2 := by omega
  all_goals obtain rfl|rfl|rfl : b=0 ∨ b=1 ∨ b=2 := by omega
  all_goals norm_num [tag,damp] at *

theorem tag_update {d b : ℕ} (h : d+1+b ≤ 2) :
    tag d b = bare (tag (d+1) b) ∧ tag d (b+1) = tilted (tag (d+1) b) := by
  obtain rfl|rfl : d=0 ∨ d=1 := by omega
  all_goals obtain rfl|rfl : b=0 ∨ b=1 := by omega
  all_goals norm_num [tag,bare,tilted] at *

variable {H : Net V} {A : Finset V} {b : V → ℕ} {x : V}

theorem updated (hx : x ∈ A) (z : V) :
    (nbr H z ∩ A).card = (nbr H z ∩ A.erase x).card + spike (nbr H x) z := by
  unfold spike
  simp only [show z ∈ nbr H x ↔ x ∈ nbr H z from nbr_symm]
  have he : nbr H z ∩ A.erase x = (nbr H z ∩ A).erase x := by ext; simp; tauto
  rw [he]
  by_cases hz : x ∈ nbr H z
  · rw [ite_eq_left hz,card_erase_add_one (mem_inter.mpr ⟨hz,hx⟩)]
  · rw [ite_eq_right hz,erase_eq_of_notMem (by simp [hz]),add_zero]

theorem fit_remove (hf : fit H A b) (hx : x ∈ A) :
    fit H (A.erase x) b ∧ fit H (A.erase x) (addAt b (nbr H x)) := by
  constructor
  · intro z hz
    have hh := hf z (mem_erase.mp hz).2
    rw [updated hx] at hh
    omega
  · intro z hz
    have hh := hf z (mem_erase.mp hz).2
    rw [updated hx] at hh
    unfold addAt
    omega

theorem code_change (hf : fit H A b) (hx : x ∈ A) {z : V} (hz : z ∈ A.erase x) :
    (z ∈ nbr H x → code H A b z ≤ 2 ∧
      code H (A.erase x) b z = bare (code H A b z) ∧
      code H (A.erase x) (addAt b (nbr H x)) z = tilted (code H A b z)) ∧
    (z ∉ nbr H x → code H (A.erase x) b z = code H A b z ∧
      code H (A.erase x) (addAt b (nbr H x)) z = code H A b z) := by
  have h := hf z (mem_erase.mp hz).2
  rw [updated hx] at h
  simp only [code,addAt,updated hx (H := H) z]
  constructor
  · intro hu
    simp only [spike,hu,↓reduceIte] at h ⊢
    have ht := tag_ok h
    exact ⟨by omega,tag_update h⟩
  · intro hu
    simp [spike,hu]

theorem arise (hs : simple H) (_hx : x ∈ A) : nbr H x ∩ A ⊆ A.erase x :=
  fun _ hz => mem_erase.mpr ⟨fun h => hs.self x (h ▸ (mem_inter.mp hz).1),(mem_inter.mp hz).2⟩

theorem replace (t u : V → ℕ) {D B : Finset V} (hd : D ⊆ B) (i j : ℕ)
    (ht : ∀ z ∈ D, t z = i) (hu : ∀ z ∈ D, u z = j)
    (he : ∀ z ∈ B, z ∉ D → u z = t z) :
    emit B u = emit B t - D.card * token i + D.card * token j := by
  have hm : ∀ (f : V → ℕ) (a : ℕ), (∀ z ∈ D, f z = a) →
      emit B f = emit (B \ D) f + D.card * token a := by
    intro f a hf
    unfold emit
    rw [← sum_sdiff hd (f := fun z => token (f z)),
      sum_congr (s₁ := D) rfl (g := fun _ => token a) (fun _ hz => by rw [hf _ hz]),
      sum_const,nsmul_eq_mul,Nat.cast_id]
  have he' : emit (B \ D) u = emit (B \ D) t :=
    sum_congr rfl fun z hz => by rw [he z (mem_sdiff.mp hz).1 (mem_sdiff.mp hz).2]
  rw [hm u _ hu,hm t _ ht,he',Nat.add_sub_cancel]

theorem local_codes (hs : simple H) (hf : fit H A b) (hx : x ∈ A) (i : ℕ)
    (hi : ∀ z ∈ nbr H x ∩ A, code H A b z = i) :
    let m := (nbr H x ∩ A).card
    let w := emit (A.erase x) (code H A b)
    emit (A.erase x) (code H (A.erase x) b) = w - m*token i + m*token (bare i) ∧
      emit (A.erase x) (code H (A.erase x) (addAt b (nbr H x))) =
        w - m*token i + m*token (tilted i) := by
  have hd := arise hs hx
  have ht : ∀ z ∈ A.erase x, z ∉ nbr H x ∩ A → z ∉ nbr H x :=
    fun z hz hn he => hn (mem_inter.mpr ⟨he,(mem_erase.mp hz).2⟩)
  constructor
  · apply replace _ _ hd _ _ hi
    · intro z hz
      exact ((code_change hf hx (hd hz)).1 (mem_inter.mp hz).1).2.1.trans (congrArg bare (hi z hz))
    · exact fun z hz hn => ((code_change hf hx hz).2 (ht z hz hn)).1
  · apply replace _ _ hd _ _ hi
    · intro z hz
      exact ((code_change hf hx (hd hz)).1 (mem_inter.mp hz).1).2.2.trans (congrArg tilted (hi z hz))
    · exact fun z hz hn => ((code_change hf hx hz).2 (ht z hz hn)).2

#print axioms local_codes
end
end WoW389.Lottery.DP
