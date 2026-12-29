import DigitSparse
open Finset
open scoped Classical
noncomputable section
namespace GridCore
variable {α β : Type} (V : Finset β) (P Q : Finset α) (f : α → Bool → β)

def live (D : Finset β) := P.filter fun p => ∀ b, f p b ∉ D

def covers : Prop := ∀ p ∈ P, ∀ b, f p b ∈ V

def stable (t : ℕ) : Prop :=
  ∀ p ∈ P, ∀ b, t ≤ (Q.filter (fun q => f p b = f q b ∧ q ≠ p)).card

theorem witness {D : Finset β} {v : β} (hv : v ∉ D)
    {p : α} (hp : p ∈ choices P f D v) : p ∈ live P f D ∧ ∃ b, f p b = v := by
  obtain ⟨hp,b,hb,hc⟩ := mem_filter.mp hp
  refine ⟨mem_filter.mpr ⟨hp,?_⟩,b,hb⟩
  intro a
  cases a <;> cases b <;> simp_all

theorem active {D : Finset β} {t : ℕ} (hD : D.card < V.card)
    (h : ∀ v ∈ V, v ∉ D → t < (choices P f D v).card) :
    (live P f D).Nonempty := by
  obtain ⟨v,hv,hn⟩ := exists_mem_notMem_of_card_lt_card hD
  obtain ⟨p,hp⟩ := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) (h v hv hn))
  exact ⟨p,(witness P f hn hp).1⟩

theorem sufficient {D : Finset β} {t : ℕ} (hc : covers V P f)
    (ht : ∀ x y a b, f x a = f y b → a = b)
    (h : ∀ v ∈ V, v ∉ D → t < (choices Q f D v).card) :
    stable (live P f D) (live Q f D) f t := by
  intro p hp b
  obtain ⟨hp,hw⟩ := mem_filter.mp hp
  have hu := h (f p b) (hc p hp b) (hw b)
  apply le_trans (b:=((choices Q f D (f p b)).erase p).card)
  · rw [card_erase_eq_ite]
    split <;> omega
  apply card_le_card
  intro q hq
  obtain ⟨hn,hq⟩ := mem_erase.mp hq
  obtain ⟨hl,a,ha⟩ := witness Q f (hw b) hq
  have he := ht _ _ _ _ ha
  subst a
  exact mem_filter.mpr ⟨hl,ha.symm,hn⟩

theorem play {m d t s : ℕ} (hi : Function.Injective (ends f))
    (hp : m^10 * fourth V (matrix P f) ≤ s^8)
    (hq : m^10 * fourth V (matrix Q f) ≤ s^8)
    (hc : m*t + losses V P f d + losses V Q f d + 4*s < m*d)
    (hm : m ≤ V.card) (hP : covers V P f) (hQ : covers V Q f)
    (ht : ∀ x y a b, f x a = f y b → a = b) :
    ∃ D ⊆ V, D.card < m ∧ (live P f D).Nonempty ∧ (live Q f D).Nonempty ∧
    stable (live P f D) (live Q f D) f t ∧ stable (live Q f D) (live P f D) f t := by
  obtain ⟨D,hd,hd',ha⟩ := dense_core V P Q f hi hp hq hc
  have hx := fun v hv hn => (ha v hv hn).1
  have hy := fun v hv hn => (ha v hv hn).2
  exact ⟨D,hd,hd',active V P f (hd'.trans_le hm) hx,active V Q f (hd'.trans_le hm) hy,
    sufficient V P Q f hP ht hy,sufficient V Q P f hQ ht hx⟩

#print axioms witness
#print axioms active
#print axioms sufficient
#print axioms play
end GridCore
