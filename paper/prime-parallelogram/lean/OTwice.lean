import PLift

/-! In the branch with value zero at four, lift odd powers with scale two. -/
namespace PrimeLaw.OddPairs

open Sift

lemma choose_anchor {n l : ℕ} (hn : n%2=1) :
    ∃ q : ℕ, q.Prime ∧ 2 < q ∧ q ≤ 13 ∧ q ≠ l ∧ (2*n+8-2*(q%4))%8 = 4 := by
  by_cases h : n%4=1
  · by_cases e : l = 3
    · exact ⟨7,by decide,by decide,by decide,by omega,by omega⟩
    · exact ⟨3,by decide,by decide,by decide,by omega,by omega⟩
  · by_cases e : l = 5
    · exact ⟨13,by decide,by decide,by decide,by omega,by omega⟩
    · exact ⟨5,by decide,by decide,by decide,by omega,by omega⟩

theorem twice_large {l j : ℕ} (hl : l.Prime) (hj : 2 ≤ j)
    (hn : 10000 < l^j) (hodd : l^j%2=1) (T : ℕ) :
    ∃ p q u : ℕ, p.Prime ∧ q.Prime ∧ 2 < q ∧ q ≤ 13 ∧ q < p ∧ T < p ∧
      p+q = 2*l^j*u ∧ u.Coprime (2*l^j) ∧ Good u ∧ (p-q)%8=4 := by
  let n := l^j
  change 10000 < n at hn
  change n%2=1 at hodd
  let m := 2*l*(4*n)
  have hs : Covers m (2*l) := by
    have h := scale_cover (l:=l) (j:=j)
    have ho : l^j%2≠0 := by change n%2 ≠ 0; omega
    simpa only [scale,ho,↓reduceIte] using h
  have hly : l ∣ n := dvd_pow_self _ (by omega)
  have he : 2 ∣ m := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have hl0 := hl.pos
  have hm : 0 < m := by unfold m; positivity
  obtain ⟨q,hq,h2,h13,hne,h4⟩ := choose_anchor (l:=l) hodd
  have hq' := hq.eq_two_or_odd.resolve_left (by omega)
  have ha : (2*n-q).Coprime m := by
    apply hs
    refine Nat.coprime_mul_iff_right.mpr ⟨(two_coprime _ (by omega)).symm,?_⟩
    apply Nat.Coprime.symm
    apply hl.coprime_iff_not_dvd.mpr
    intro h
    have hh := Nat.dvd_sub (dvd_mul_of_dvd_right hly 2) h
    rw [show 2*n-(2*n-q)=q by omega] at hh
    exact hne ((Nat.prime_dvd_prime_iff_eq hl hq).mp hh).symm
  obtain ⟨x,p,hp,hp',hx,hpa,ha'⟩ := progression hl hm he hs ha q (max (2*n) T)
  obtain ⟨k,hk⟩ := (Nat.modEq_iff_dvd' (show 2*n-q ≤ p by omega)).mp hpa.symm
  let u := 1 + 2*l*(2*k)
  have heq : p+q = 2*n*u := by
    rw [show 2*n*u = 2*n + m*k by unfold u m; ring]
    omega
  have h8 : 8 ∣ m*k := ⟨l*n*k,by unfold m; ring⟩
  have hh : (p-q)%8 = 4 := by omega
  have hu : u.Coprime (2*l) :=
    ((Nat.coprime_add_mul_left_right _ _ _).mpr (Nat.coprime_one_right _)).symm
  obtain ⟨hu2,hul⟩ := Nat.coprime_mul_iff_right.mp hu
  refine ⟨p,q,u,hp,hq,h2,h13,by omega,by omega,heq,hu2.mul_right (hul.pow_right _),?_,hh⟩
  have hd : u ∣ p+q := heq.symm ▸ dvd_mul_left _ _
  have := Nat.le_of_dvd (by omega : 0 < p+q) hd
  apply good_of_exclusions (x:=x) (m:=m) (by unfold u; omega) (by omega)
  · exact fun r hr h => (ha' r hr).1 (h.trans hd)
  · intro r hr hm' h
    have hu' : r ∣ u := (dvd_pow_self _ (by decide : 2 ≠ 0)).trans h
    exact hr.coprime_iff_not_dvd.mp (hu.of_dvd_left hu') (cover_factor hs hr hm')

end PrimeLaw.OddPairs
