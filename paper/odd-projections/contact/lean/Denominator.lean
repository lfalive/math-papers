import SlopeRecords

/-! The denominator step in Section 14, after a one-dimensional integer
    projection and normalization of the lowest exponents to zero. -/
namespace FourContact
open Finset
noncomputable section

/-- Equality of two binary polynomials, coefficient by coefficient:
    F(t^q) H(t) = F(t^p). -/
def Substitution (S H : Finset ℕ) (p q : ℕ) : Prop :=
  ∀ k, (∑ x ∈ S, ∑ y ∈ H, occ (q * x + y) k) = ∑ x ∈ S, occ (p * x) k

theorem excludes_large_denominator {S H : Finset ℕ} {p q : ℕ} (hm : 0 ∈ H)
    (hpos : ∃ x ∈ S, 0 < x) (hcop : p.Coprime q)
    (hsmall : ∀ x ∈ S, x < q) (he : Substitution S H p q) : False := by
  obtain ⟨x,hx,hx'⟩ := hpos
  let T := H.filter (q ∣ ·)
  have h0 : 0 ∈ T := mem_filter.mpr ⟨hm,Nat.dvd_zero q⟩
  let a := S.max' ⟨x,hx⟩
  let b := T.max' ⟨0,h0⟩
  have ha : a ∈ S := S.max'_mem _
  have hb : b ∈ T := T.max'_mem _
  have ha' : 0 < a := hx'.trans_le (S.le_max' x hx)
  have hq := ha'.trans (hsmall a ha)
  let k := q * a + b
  have hk : 0 < k := (Nat.mul_pos hq ha').trans_le (Nat.le_add_right _ _)
  obtain ⟨hb',hbq⟩ := mem_filter.mp hb
  have hkq : q ∣ k := (Nat.dvd_add_right (Nat.dvd_mul_right q a)).mpr hbq
  have single (u : ℕ) (hu : u ∈ S) (v : ℕ) (hv : v ∈ H) (e : q * u + v = k) :
      u = a ∧ v = b := by
    have hd : q ∣ v := (Nat.dvd_add_right (Nat.dvd_mul_right q u)).mp (e.symm ▸ hkq)
    have le : v ≤ b := T.le_max' v (mem_filter.mpr ⟨hv,hd⟩)
    have lu : u ≤ a := S.le_max' u hu
    have eu : u = a := by
      by_contra h
      have hs := Nat.mul_lt_mul_of_pos_left (lt_of_le_of_ne lu h) hq
      exact (add_lt_add_of_lt_of_le hs le).ne e
    rw [eu] at e
    exact ⟨eu,Nat.add_left_cancel e⟩
  have lhs : (∑ u ∈ S, ∑ v ∈ H, occ (q * u + v) k) = 1 := by
    rw [sum_eq_single_of_mem a ha]
    · rw [sum_eq_single_of_mem b hb']
      · exact ite_eq_left rfl
      · exact fun v hv hne => ite_eq_right fun e => hne (single a ha v hv e).2
    · exact fun u hu hne => sum_eq_zero fun v hv =>
        ite_eq_right fun e => hne (single u hu v hv e).1
  have rhs : (∑ u ∈ S, occ (p * u) k) = 0 := by
    refine sum_eq_zero fun u hu => ite_eq_right fun e => ?_
    have hd := hcop.symm.dvd_of_dvd_mul_left (show q ∣ p * u by rwa [e])
    rw [Nat.eq_zero_of_dvd_of_lt hd (hsmall u hu),mul_zero] at e
    exact hk.ne e
  exact one_ne_zero (lhs.symm.trans ((he k).trans rhs))

theorem denominator {S : Finset ℕ} {p q : ℕ} (hq : 0 < q)
    (hpos : ∃ x ∈ S, 0 < x) (hcop : p.Coprime q)
    (he : ∀ n : ℕ, 0 < n → ∃ H : Finset ℕ, 0 ∈ H ∧ Substitution S H (p^n) (q^n)) :
    q = 1 := by
  by_contra h
  have h2 : 2 ≤ q := by omega
  obtain ⟨x,hx,hx'⟩ := hpos
  let n := S.max' ⟨x,hx⟩
  have hn : 0 < n := hx'.trans_le (S.le_max' x hx)
  obtain ⟨H,hm,e⟩ := he n hn
  refine excludes_large_denominator hm ⟨x,hx,hx'⟩ (hcop.pow n n) ?_ e
  exact fun u hu => (S.le_max' u hu).trans_lt
    ((Nat.lt_two_pow_self (n:=n)).trans_le (Nat.pow_le_pow_left h2 n))

end
end FourContact

#print axioms FourContact.excludes_large_denominator
#print axioms FourContact.denominator
