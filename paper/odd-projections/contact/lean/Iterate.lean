import Denominator

/-! Iterating a binary polynomial substitution without importing
    the polynomial library. The product of supports is computed by
    discarding the exponents with even multiplicity. -/
namespace FourContact
open Finset
noncomputable section
variable {I : Type}

def coeff (F : Finset I) (e : I → ℕ) (k : ℕ) : Bit := ∑ i ∈ F, occ (e i) k

lemma evaluate (F : Finset I) (e : I → ℕ) (W : Finset ℕ)
    (hw : ∀ i ∈ F, e i ∈ W) (g : ℕ → Bit) :
    (∑ i ∈ F, g (e i)) = ∑ k ∈ W, coeff F e k * g k := by
  simp only [coeff,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_eq_single_of_mem (e i) (hw i hi)]
  · simp [occ]
  · exact fun k _ hk => by simp [occ,Ne.symm hk]

def support (F : Finset I) (e : I → ℕ) :=
  (F.image e).filter (fun k => coeff F e k = 1)

lemma discard (F : Finset I) (e : I → ℕ) (g : ℕ → Bit) :
    ∑ k ∈ support F e, g k = ∑ i ∈ F, g (e i) := by
  have b : ∀ x : Bit, x = 0 ∨ x = 1 := by decide
  rw [evaluate F e (F.image e) (fun i hi => mem_image_of_mem _ hi),support,sum_filter]
  refine sum_congr rfl fun k _ => ?_
  rcases b (coeff F e k) with h|h <;> simp [h]

namespace Substitution
variable {S H J : Finset ℕ} {p q a b : ℕ}

lemma test (h : Substitution S H p q) (g : ℕ → Bit) :
    ∑ x ∈ S, ∑ y ∈ H, g (q * x + y) = ∑ x ∈ S, g (p * x) := by
  let e := fun i : ℕ × ℕ => q * i.1 + i.2
  let f := fun i : ℕ => p * i
  let W := (S ×ˢ H).image e ∪ S.image f
  have he : ∀ i ∈ S ×ˢ H, e i ∈ W := fun i hi => mem_union_left _ (mem_image_of_mem _ hi)
  have hf : ∀ i ∈ S, f i ∈ W := fun i hi => mem_union_right _ (mem_image_of_mem _ hi)
  change (∑ x ∈ S, ∑ y ∈ H, g (e (x,y))) = ∑ x ∈ S, g (f x)
  have hh : (∑ i ∈ S ×ˢ H, g (e i)) = ∑ x ∈ S, ∑ y ∈ H, g (e (x,y)) := by rw [sum_product]
  rw [← hh, evaluate _ _ W he, evaluate _ _ W hf]
  exact sum_congr rfl fun k _ => congrArg (· * g k) (by
    unfold coeff
    rw [sum_product]
    exact h k)

lemma compose (h : Substitution S H p q) (j : Substitution S J a b)
    (hh : 0 ∈ H) (hj : 0 ∈ J) (hb : 0 < b) (hp : 0 < p) :
    ∃ B, 0 ∈ B ∧ Substitution S B (p * a) (q * b) := by
  let e := fun i : ℕ × ℕ => b * i.1 + p * i.2
  refine ⟨support (H ×ˢ J) e,?_,fun k => ?_⟩
  · have h0 : (0,0) ∈ H ×ˢ J := mem_product.mpr ⟨hh,hj⟩
    refine mem_filter.mpr ⟨mem_image.mpr ⟨_,h0,by simp [e]⟩,?_⟩
    unfold coeff
    rw [sum_eq_single_of_mem (0,0) h0]
    · simp [occ,e]
    · rintro ⟨u,v⟩ _ hn
      refine ite_eq_right fun he => hn ?_
      have h' : b * u + p * v = 0 := he
      obtain ⟨s,t⟩ := Nat.add_eq_zero_iff.mp h'
      exact Prod.ext ((Nat.mul_eq_zero.mp s).resolve_left hb.ne')
        ((Nat.mul_eq_zero.mp t).resolve_left hp.ne')
  · calc
      _ = ∑ x ∈ S, ∑ y ∈ H, ∑ z ∈ J, occ (b * (q * x + y) + p * z) k := by
        refine sum_congr rfl fun x _ => ?_
        rw [discard _ _ (fun w => occ (q * b * x + w) k),sum_product]
        exact sum_congr rfl fun y _ => sum_congr rfl fun z _ => congrArg (occ · k) (by
          dsimp [e]
          rw [mul_add, mul_comm q b, mul_assoc b q,add_assoc])
      _ = ∑ x ∈ S, ∑ z ∈ J, occ (b * (p * x) + p * z) k :=
        h.test (fun w => ∑ z ∈ J, occ (b * w + p * z) k)
      _ = ∑ x ∈ S, ∑ z ∈ J, occ (p * (b * x + z)) k := by
        simp only [mul_add,mul_left_comm b p]
      _ = _ := by
        rw [j.test (fun w => occ (p * w) k)]
        simp only [mul_assoc]


lemma iterate (h : Substitution S H p q) (hh : 0 ∈ H)
    (hq : 0 < q) (hp : 0 < p) (n : ℕ) (hn : 0 < n) :
    ∃ B, 0 ∈ B ∧ Substitution S B (p^n) (q^n) := by
  induction n with
  | zero => exact (Nat.not_lt_zero _ hn).elim
  | succ n ih =>
    by_cases hn' : n = 0
    · simpa [hn'] using (show ∃ B, 0 ∈ B ∧ Substitution S B p q from ⟨H,hh,h⟩)
    obtain ⟨B,hb,f⟩ := ih (Nat.pos_of_ne_zero hn')
    rw [pow_succ,pow_succ]
    exact f.compose h hb hh hq (pow_pos hp n)

theorem integer (h : Substitution S H p q) (hh : 0 ∈ H)
    (hq : 0 < q) (hp : 0 < p) (hpos : ∃ x ∈ S, 0 < x) (hc : p.Coprime q) :
    q = 1 := denominator hq hpos hc (h.iterate hh hq hp)

end Substitution
end
end FourContact

#print axioms FourContact.Substitution.compose
#print axioms FourContact.Substitution.integer
