import PMark
import PTransfer

namespace PrimeLaw.Sift

open Finset

lemma minus_residue {d y t : ℕ} (hd : 0 < d) (h : d ∣ y+t) :
    y ≡ d-(t%d) [MOD d] := by
  have hh : d-(t%d)+t ≡ 0 [MOD d] := by
    have ht := Nat.mod_lt t hd
    calc
      _ ≡ d-(t%d)+(t%d) [MOD d] := (Nat.mod_modEq t d).symm.add_left _
      _ = d := Nat.sub_add_cancel ht.le
      _ ≡ 0 [MOD d] := Nat.modEq_zero_iff_dvd.mpr dvd_rfl
  exact Nat.ModEq.add_right_cancel' t ((Nat.modEq_zero_iff_dvd.mpr h).trans hh.symm)

def Avoid (x m y t : ℕ) : Prop :=
  ∀ r ∈ primes x m, (¬ modulus r ∣ y+t) ∧ ¬ y ≡ t [MOD modulus r]

lemma choose_outside {x m a : ℕ} {B : ℝ} (t : ℕ) (F : Finset ℕ)
    (h : ∀ f : ℕ → ℕ, ((exceptions x m a f).card:ℝ) ≤ B)
    (hbig : 2*B + F.card < ((pool x m a).card:ℝ)) :
    ∃ y ∈ pool x m a, y ∉ F ∧ Avoid x m y t := by
  let g := fun r => modulus r - t % modulus r
  let k : ℕ → ℕ := fun _ => t
  let A := exceptions x m a g
  let D := exceptions x m a k
  have hs : (A ∪ D ∪ F).card < (pool x m a).card := by
    have hi : ((A ∪ D ∪ F).card : ℝ) ≤ (A.card:ℝ) + D.card + F.card := by
      exact_mod_cast (card_union_le (A ∪ D) F).trans (Nat.add_le_add_right (card_union_le A D) _)
    have ha : (A.card:ℝ) ≤ B := h g
    have hb : (D.card:ℝ) ≤ B := h k
    exact_mod_cast (show ((A ∪ D ∪ F).card : ℝ) < (pool x m a).card by linarith)
  obtain ⟨y,hy,hout⟩ := exists_mem_notMem_of_card_lt_card hs
  have hx := (mem_pool.mp hy).1.1
  simp only [mem_union,not_or] at hout
  refine ⟨y,hy,hout.2,?_⟩
  intro r hr
  constructor
  · intro hd
    have hm := minus_residue (modulus_pos (properties hr).1) hd
    exact hout.1.1 (mem_biUnion.mpr ⟨r,hr,mem_inter.mpr ⟨hy,mem_strip.mpr ⟨hx,hm⟩⟩⟩)
  · intro hd
    exact hout.1.2 (mem_biUnion.mpr ⟨r,hr,mem_inter.mpr ⟨hy,mem_strip.mpr ⟨hx,hd⟩⟩⟩)

lemma good_of_exclusions {x m n : ℕ} (hn : 0 < n) (hs : n ≤ 2*x)
    (hnc : ∀ r ∈ primes x m, ¬ modulus r ∣ n)
    (hbad : ∀ r : ℕ, r.Prime → r ∣ m → ¬r^2 ∣ n) : Good n := by
  refine ⟨hn, ?_⟩
  intro r j hr hj hd
  by_contra! hl
  have h : modulus r ∣ n := (modulus_dvd hj hl).trans hd
  have hsq := (Nat.pow_dvd_pow r hj).trans hd
  have ht : r ≤ Nat.sqrt (2*x) := Nat.le_sqrt'.mpr ((Nat.le_of_dvd hn hsq).trans hs)
  have hc : r.Coprime m := hr.coprime_iff_not_dvd.mpr (fun hm => hbad r hr hm hsq)
  exact hnc r (mem_filter.mpr ⟨mem_Icc.mpr ⟨hr.two_le,ht⟩,hr,hc⟩) h

lemma prime_avoid {p q : ℕ} (ha : Avoid p 1 q p) (hlt : q < p) :
    Good (p+q) ∧ Good (p-q) := by
  have hc (n : ℕ) (hn : 0 < n) (hs : n ≤ 2*p) (he : ∀ r ∈ primes p 1, ¬modulus r ∣ n) :
      Good n := good_of_exclusions hn hs he fun r hr hd => False.elim (hr.not_dvd_one hd)
  constructor
  · apply hc _ (by omega) (by omega)
    rw [add_comm p q]
    exact fun r hr => (ha r hr).1
  · apply hc _ (by omega) (by omega)
    exact fun r hr hd => (ha r hr).2 ((Nat.modEq_iff_dvd' hlt.le).mpr hd)

end PrimeLaw.Sift
