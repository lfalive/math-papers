import CarryClasses
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.Index
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith

/-! The point set exists in the actual cyclic group of order p²+p+1. -/

noncomputable section
open Finset
namespace SingerCarry

abbrev scalars (K : Type*) [Field K] := (Units.map (⊥ : Subfield K).subtype.toMonoidHom).range

variable {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]

theorem scalars_iff (x : Kˣ) : x ∈ scalars K ↔ (x : K) = frobenius K p (x : K) := by
  rw [frobenius_def, eq_comm, ← Subfield.mem_bot_iff_pow_eq_self K p]
  constructor
  · rintro ⟨u, rfl⟩
    exact u.val.property
  · intro h
    let a : (⊥ : Subfield K) := ⟨x, h⟩
    have ha : a ≠ 0 := fun he => x.ne_zero (congrArg Subtype.val he)
    exact ⟨Units.mk0 a ha, Units.ext rfl⟩

theorem scalars_size : Nat.card (scalars K) = p - 1 := by
  have hinj : Function.Injective (Units.map (⊥ : Subfield K).subtype.toMonoidHom) :=
    Units.map_injective (⊥ : Subfield K).subtype.injective
  rw [scalars, ← Nat.card_congr (MonoidHom.ofInjective hinj).toEquiv, Nat.card_units,
    Subfield.card_bot K p]

theorem quotient_size (hc : Nat.card K = p^3) :
    Nat.card (Additive (Kˣ ⧸ scalars K)) = p^2+p+1 := by
  have h := (scalars K).card_mul_index
  rw [scalars_size p, Subgroup.index_eq_card, Nat.card_units, hc] at h
  change Nat.card (Kˣ ⧸ scalars K) = _
  have hp := (Fact.out : p.Prime).one_lt
  apply Nat.eq_of_mul_eq_mul_left (Nat.sub_pos_of_lt hp)
  rw [h]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hp.le
  rw [Nat.add_sub_cancel_left, add_comm 1 m]
  rw [show (m+1)^3 = m*((m+1)^2+(m+1)+1)+1 by ring, Nat.add_sub_cancel]

def encode {G : Type*} [AddCommGroup G] (e : Additive (Kˣ ⧸ scalars K) ≃+ G)
    (x : K) : G :=
  open Classical in
  if hx : x = 0 then 0 else e (Additive.ofMul
    ((QuotientGroup.mk' (scalars K)) (Units.mk0 x hx)))

theorem encode_apply {G : Type*} [AddCommGroup G] (e : Additive (Kˣ ⧸ scalars K) ≃+ G)
    {x : K} (hx : x ≠ 0) :
    encode e x = e (Additive.ofMul ((QuotientGroup.mk' (scalars K)) (Units.mk0 x hx))) := by
  rw [encode, dite_eq_right hx]

theorem cyclic_model [Finite K] (hc : Nat.card K = p^3) :
    Nonempty (Model K (ZMod (p^2+p+1))) := by
  classical
  let _ := Fintype.ofFinite K
  let _ : IsCyclic (Kˣ ⧸ scalars K) :=
    isCyclic_of_surjective (QuotientGroup.mk' _) (QuotientGroup.mk'_surjective _)
  let e : Additive (Kˣ ⧸ scalars K) ≃+ ZMod (p^2+p+1) :=
    (zmodAddCyclicAddEquiv (G := Additive (Kˣ ⧸ scalars K)) inferInstance).symm.trans
      (ZMod.ringEquivCongr (quotient_size p hc)).toAddEquiv
  refine ⟨⟨frobenius K p, ?_, encode e, ?_, ?_, ?_⟩⟩
  · intro x
    have hx := FiniteField.pow_card x
    rw [← Nat.card_eq_fintype_card, hc, show p^3 = (p*p)*p by ring, pow_mul, pow_mul] at hx
    exact hx
  · intro a
    obtain ⟨x,hx⟩ := (QuotientGroup.mk'_surjective (scalars K)) (Additive.toMul (e.symm a))
    refine ⟨x, x.ne_zero, ?_⟩
    rw [encode_apply e x.ne_zero]
    rw [show Units.mk0 (x : K) x.ne_zero = x by exact Units.ext rfl]
    rw [hx]
    exact e.apply_symm_apply a
  · intro x y hx hy
    rw [encode_apply e (mul_ne_zero hx hy), encode_apply e hx, encode_apply e hy, ← map_add]
    rw [show Units.mk0 (x*y) (mul_ne_zero hx hy) = Units.mk0 x hx * Units.mk0 y hy by
      exact Units.ext rfl]
    apply congrArg e
    exact congrArg Additive.ofMul (map_mul (QuotientGroup.mk' (scalars K))
      (Units.mk0 x hx) (Units.mk0 y hy))
  · intro x hx
    rw [encode_apply e hx, map_eq_zero_iff e e.injective]
    exact (QuotientGroup.eq_one_iff _).trans (scalars_iff p (Units.mk0 x hx))

/-- A cyclic difference set with the uniform twelve-shift property. -/
theorem singer_carry :
    ∃ P : Finset (ZMod (p^2+p+1)), P.card = p+1 ∧
      (∀ d, d ≠ 0 → ∃ a ∈ P, ∃ b ∈ P, a - b = d) ∧
      (∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ P, ∀ d ∈ P, a ≠ b → a - b = c - d → a = c ∧ b = d) ∧
      ∀ i j k l e, i - k ≠ e → j - l ≠ e →
        ∀ U : Finset (ZMod (p^2+p+1)),
          (∀ v ∈ U, Bad (· ∈ P) i j k l e v) → U.card ≤ 12 := by
  classical
  let G := ZMod (p^2+p+1)
  obtain ⟨M⟩ := cyclic_model p (GaloisField.card p 3 (by decide))
  let P := univ.filter M.point
  have mem (x : G) : x ∈ P ↔ M.point x := by simp [P]
  have cover (d : G) (hd : d ≠ 0) : ∃ a ∈ P, ∃ b ∈ P, a - b = d := by
    obtain ⟨a, b, ha, hb, he⟩ := M.cover hd
    exact ⟨a, (mem _).mpr ha, b, (mem _).mpr hb, he⟩
  have uniq (a : G) (ha : a ∈ P) (b : G) (hb : b ∈ P) (c : G) (hc : c ∈ P) (d : G)
      (hd : d ∈ P) (hne : a ≠ b) (he : a - b = c - d) : a = c ∧ b = d :=
    M.unique ((mem _).mp ha) ((mem _).mp hb) ((mem _).mp hc) ((mem _).mp hd) hne he
  refine ⟨P, ?_, cover, uniq, ?_⟩
  · let diff : G × G → G := fun x => x.1 - x.2
    have hinj : Set.InjOn diff (↑P.offDiag) := by
      intro x hx y hy he
      obtain ⟨ha, hb, hn⟩ := mem_offDiag.mp hx
      obtain ⟨hc, hd, _⟩ := mem_offDiag.mp hy
      obtain ⟨h1,h2⟩ := uniq _ ha _ hb _ hc _ hd hn he
      exact Prod.ext h1 h2
    have hall : P.offDiag.image diff = univ.erase (0 : G) := by
      apply Finset.ext
      intro d
      constructor
      · intro hd
        obtain ⟨y, hy, rfl⟩ := mem_image.mp hd
        exact mem_erase.mpr ⟨sub_ne_zero.mpr (mem_offDiag.mp hy).2.2, mem_univ _⟩
      · intro hd
        obtain ⟨a, ha, b, hb, he⟩ := cover d (mem_erase.mp hd).1
        have hn : a ≠ b := sub_ne_zero.mp (he.symm ▸ (mem_erase.mp hd).1)
        exact mem_image.mpr ⟨(a,b), mem_offDiag.mpr ⟨ha, hb, hn⟩, he⟩
    have count := congrArg Finset.card hall
    rw [card_image_iff.mpr hinj, offDiag_card, card_erase_of_mem (mem_univ _), card_univ] at count
    change P.card * P.card - P.card = Fintype.card (ZMod (p^2+p+1)) - 1 at count
    rw [ZMod.card, Nat.add_sub_cancel] at count
    have hsq : P.card ≤ P.card * P.card := Nat.le_mul_self _
    have hc := congrArg (· + P.card) count
    rw [Nat.sub_add_cancel hsq] at hc
    have hp := (Fact.out : p.Prime).one_lt
    rcases lt_trichotomy P.card (p+1) with hu | hu | hu
    · nlinarith
    · exact hu
    · nlinarith
  · intro i j k l e h1 h2 U hu
    have hm : (fun z => z ∈ P) = M.point := funext fun z => propext (mem z)
    rw [hm] at hu
    exact M.twelve i j k l e h1 h2 U hu

#print axioms singer_carry
#print axioms scalars_iff
#print axioms quotient_size
#print axioms cyclic_model

end SingerCarry
