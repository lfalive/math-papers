import WdMerge
import Mathlib.Data.Finset.Prod

/-! A short closed trajectory has a short periodic description,
independent of the choice of switches. -/
open Finset
namespace BinaryDictionary

theorem tour_bits (M : ℕ) (A : Finset ℕ) (x n : ℕ) :
    ∃ b < 2^n, ∃ u < 2^n, x+2*M*b = 2^n*tour M A x n+u := by
  induction n with
  | zero => exact ⟨0,by decide,0,by decide,by simp [tour]⟩
  | succ n ih =>
    obtain ⟨b,hb,u,hu,e⟩ := ih
    let y := tour M A x n
    have h : ∃ d≤1, y+2*M*d=2*gear M A y + y%2 := by
      unfold gear
      split
      · exact ⟨1,by decide,by omega⟩
      · exact ⟨0,by decide,by omega⟩
    obtain ⟨d,hd,he⟩ := h
    have hd' := Nat.mul_le_mul_left (2^n) hd
    have ht := Nat.mul_le_mul_left (2^n) (show y%2≤1 by omega)
    rw [pow_succ,tour]
    refine ⟨b+2^n*d,by omega,u+2^n*(y%2),by omega,?_⟩
    calc
      _ = x+2*M*b+2^n*(2*M*d) := by ring
      _ = 2^n*(y+2*M*d)+u := by rw [e];unfold y; ring
      _ = _ := by rw [he]; unfold y; ring

def brief (M K : ℕ) : Finset ℕ :=
  let f := fun z : ℕ × ℕ => (2*M*z.2)/(2^z.1-1)
  let S := (range K ×ˢ range (2^K)).image f
  S ∪ S.image (fun i => i-1)

variable {M K x n : ℕ} {A : Finset ℕ}

theorem brief_bound (M K : ℕ) : (brief M K).card ≤ 2*(K*2^K) := by
  let f := fun z : ℕ × ℕ => (2*M*z.2)/(2^z.1-1)
  let S := (range K ×ˢ range (2^K)).image f
  have hs : S.card ≤ K*2^K := card_image_le.trans (by rw [card_product,card_range,card_range])
  exact (card_union_le _ _).trans (Nat.add_le_add hs (card_image_le.trans hs)
    |>.trans_eq (two_mul _).symm)

theorem short_code (hn : 0<n) (hk : n<K) (h : tour M A x n = x) :
    x ∈ brief M K := by
  obtain ⟨b,hb,u,hu,he⟩ := tour_bits M A x n
  rw [h] at he
  let d := 2^n-1
  have hp : 0<d := by have := Nat.lt_two_pow_self (n:=n);unfold d;omega
  have hd : 2*M*b=d*x+u := by
    rw [show 2^n=d+1 by unfold d;omega,add_mul,one_mul] at he
    omega
  have hf : (2*M*b)/d=x+u/d := by
    rw [hd,add_comm (d*x),Nat.add_mul_div_left _ _ hp,add_comm]
  let f := fun z : ℕ × ℕ => (2*M*z.2)/(2^z.1-1)
  let S := (range K ×ˢ range (2^K)).image f
  have hS : x+u/d∈S := by
    rw [←hf]
    exact mem_image.mpr ⟨(n,b),mem_product.mpr ⟨mem_range.mpr hk,
      mem_range.mpr (hb.trans_le (Nat.pow_le_pow_right (by decide) hk.le))⟩,rfl⟩
  have hu' : u/d < 2 := (Nat.div_lt_iff_lt_mul hp).mpr (by unfold d;omega)
  rcases show u/d=0 ∨ u/d=1 by have := Nat.zero_le (u/d); omega with h0|h1
  · rw [h0] at hS
    exact mem_union.mpr (Or.inl hS)
  · exact mem_union.mpr (Or.inr (mem_image.mpr ⟨x+u/d,hS,by rw [h1,Nat.add_sub_cancel]⟩))

theorem long_tour (hx : x < 2*M) (h : x ∉ brief M K) :
    ((range K).image (tour M A x)).card = K := by
  rw [card_image_of_injOn,card_range]
  intro i hi j hj he
  have hi := mem_range.mp hi
  have hj := mem_range.mp hj
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt|hlt
  · exact h (short_code (by omega) (by omega) (tour_repeat hx hlt he))
  · exact h (short_code (by omega) (by omega) (tour_repeat hx hlt he.symm))

end BinaryDictionary

#print axioms BinaryDictionary.tour_bits
#print axioms BinaryDictionary.brief_bound
#print axioms BinaryDictionary.short_code
#print axioms BinaryDictionary.long_tour
