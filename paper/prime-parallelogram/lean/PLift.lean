import PProgression
import PPrime

/-! The prescribed factor occurs to exactly the requested exponent. -/
namespace PrimeLaw.Sift

lemma scale_cover {l j : ℕ} :
    Covers (2*l*(scale (l^j)*l^j)) (2*l) := by
  intro d hd
  apply hd.mul_right
  obtain ⟨h₂,hl⟩ := Nat.coprime_mul_iff_right.mp hd
  apply Nat.Coprime.mul_right _ (hl.pow_right _)
  unfold scale
  split
  · exact Nat.coprime_one_right _
  · exact h₂.pow_right 2

lemma scale_four {l j : ℕ} (hl : l.Prime) (hj : 2 ≤ j) :
    4 ∣ scale (l^j) * l^j := by
  unfold scale
  split
  next h =>
    have he := Nat.prime_two.dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero h)
    have hc := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hl).mp he
    subst l
    exact dvd_mul_of_dvd_right (Nat.pow_dvd_pow 2 hj) _
  · exact dvd_mul_right _ _

lemma cover_factor {l m r : ℕ} (hs : Covers m (2*l)) (hr : r.Prime)
    (hd : r ∣ m) : r ∣ 2*l := by
  by_contra h
  exact hr.coprime_iff_not_dvd.mp (hs r (hr.coprime_iff_not_dvd.mpr h)) hd

lemma power_data {l j q : ℕ} (hl : l.Prime) (hj : 2 ≤ j)
    (hq : q.Prime) (ho : 2 < q) (hne : q ≠ l) (hy : q ≤ scale (l^j)*l^j) :
    (scale (l^j)*l^j - q).Coprime (2*l*(scale (l^j)*l^j)) := by
    let Y := scale (l^j)*l^j
    have h : q ≤ Y := hy
    refine scale_cover _ (Nat.coprime_mul_iff_right.mpr ⟨?_,?_⟩)
    · have h₂ : 4 ∣ Y := scale_four hl hj
      have hq' := hq.eq_two_or_odd.resolve_left (by omega)
      exact (two_coprime (Y-q) (by omega)).symm
    · have hd : l ∣ Y := dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _
      apply Nat.Coprime.symm
      apply hl.coprime_iff_not_dvd.mpr
      intro hh
      change l ∣ Y-q at hh
      have hv := Nat.dvd_sub hd hh
      rw [show Y - (Y-q) = q by omega] at hv
      exact hne ((Nat.prime_dvd_prime_iff_eq hl hq).mp hv).symm

lemma lift_residue {p q Y l : ℕ} (hy : q ≤ Y) (hp : Y < p)
    (hc : p ≡ Y-q [MOD 2*l*Y]) :
    ∃ u : ℕ, p+q = Y*u ∧ u.Coprime (2*l) ∧ 0 < u := by
  obtain ⟨k,hk⟩ := (Nat.modEq_iff_dvd' (show Y-q ≤ p by omega)).mp hc.symm
  refine ⟨1 + 2*l*k,?_,?_,by omega⟩
  · rw [show Y*(1+2*l*k) = Y + 2*l*Y*k by ring]
    omega
  · exact ((Nat.coprime_add_mul_left_right _ _ _).mpr (Nat.coprime_one_right _)).symm

lemma good_of_lift {p q u x Y m l : ℕ}
    (hl : l.Prime) (hs : Covers m (2*l)) (hy : 4 ∣ Y) (hly : l ∣ Y)
    (hq : q.Prime) (ho : 2 < q) (hne : q ≠ l)
    (hlt : q < p) (hx : p ≤ x) (ha : Avoid x m p q)
    (he : p+q = Y*u) (hc : u.Coprime (2*l)) (hu : 0 < u) :
    Good u ∧ Good (p-q) := by
  constructor
  · have hd : u ∣ p+q := he.symm ▸ dvd_mul_left _ _
    have hux := Nat.le_of_dvd (by omega : 0 < p+q) hd
    apply good_of_exclusions (x:=x) (m:=m) hu (by omega)
    · exact fun r hr h => (ha r hr).1 (h.trans hd)
    · intro r hr hm h
      have hu' : r ∣ u := (dvd_pow_self _ (by decide : 2 ≠ 0)).trans h
      exact hr.coprime_iff_not_dvd.mp (hc.of_dvd_left hu') (cover_factor hs hr hm)
  · apply good_of_exclusions (x:=x) (m:=m) (by omega) (by omega)
    · exact fun r hr h => (ha r hr).2 ((Nat.modEq_iff_dvd' hlt.le).mpr h).symm
    · intro r hr hm h
      have h₁ : 4 ∣ p+q := by rw [he]; exact dvd_mul_of_dvd_left hy _
      have h₂ := hq.eq_two_or_odd.resolve_left (by omega)
      rcases hr.dvd_mul.mp (cover_factor hs hr hm) with hr₂|hrl
      · have : r = 2 := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp hr₂
        subst r
        omega
      · have : r = l := (Nat.prime_dvd_prime_iff_eq hr hl).mp hrl
        subst r
        have hb : l ∣ p+q := by rw [he]; exact dvd_mul_of_dvd_left hly _
        have hd : l ∣ p-q := (dvd_pow_self _ (by decide : 2 ≠ 0)).trans h
        have h₃ := Nat.dvd_sub hb hd
        rw [show p+q-(p-q)=2*q by omega] at h₃
        rcases hl.dvd_mul.mp h₃ with h₄|h₄
        · have := (Nat.prime_dvd_prime_iff_eq hl Nat.prime_two).mp h₄
          subst l
          omega
        · exact hne ((Nat.prime_dvd_prime_iff_eq hl hq).mp h₄).symm

theorem lift_large {l j q : ℕ} (hl : l.Prime) (hj : 2 ≤ j)
    (hq : q.Prime) (ho : 2 < q) (hne : q ≠ l) (hy : q ≤ scale (l^j)*l^j)
    (T : ℕ) :
    ∃ p u : ℕ, p.Prime ∧ T < p ∧ q < p ∧
      p + q = scale (l^j)*l^j*u ∧ u.Coprime (2*l^j) ∧ Good u ∧ Good (p-q) := by
  let Y := scale (l^j) * l^j
  have hy' : q ≤ Y := hy
  have hy0 : 0 < Y := by omega
  have hl0 := hl.pos
  have hm : 0 < 2*l*Y := by positivity
  have hev : 2 ∣ 2*l*Y := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have hly : l ∣ Y := dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _
  have hco : (Y-q).Coprime (2*l*Y) := power_data hl hj hq ho hne hy
  obtain ⟨x,p,hp,hp',hx,hpa,ha⟩ :=
    progression hl hm hev scale_cover hco q (max T Y)
  obtain ⟨u,he,hc,hu⟩ := lift_residue hy' (by omega) hpa
  have hgood := good_of_lift hl scale_cover (scale_four hl hj) hly
    hq ho hne (by omega) hx ha he hc hu
  obtain ⟨h2,hr⟩ := Nat.coprime_mul_iff_right.mp hc
  exact ⟨p,u,hp,by omega,by omega,he,h2.mul_right (hr.pow_right _),hgood⟩

theorem power_step : PowerStep := by
  intro l j hl hj hhigh
  obtain ⟨q,hq,ho,hs,hne⟩ : ∃ q : ℕ, q.Prime ∧ 2 < q ∧ q ≤ 5 ∧ q ≠ l := by
    by_cases h : l = 3
    · exact ⟨5,by decide,by decide,by decide,by omega⟩
    · exact ⟨3,by decide,by decide,by decide,by omega⟩
  have hy : q ≤ scale (l^j)*l^j := by unfold scale; split <;> omega
  obtain ⟨p,u,hp,_,hlt,he,hc,hgood⟩ := lift_large hl hj hq ho hne hy 0
  exact ⟨p,q,u,hp,hq,hlt,he,hc,hgood⟩

end PrimeLaw.Sift

namespace PrimeLaw

/-- Classification on the positive integers for distinct prime pairs. -/
theorem strict_solutions {f : ℕ → ℂ} (F : Strict f) :
    (∀ n : ℕ, 0 < n → f n = (n:ℂ)^2) ∨
    (∀ n : ℕ, 0 < n → f n = if n%2 = 1 then 1 else if n%4 = 0 then 4 else 0) :=
  classification Sift.prime_step Sift.power_step F

/-- Any one diagonal equation, with zero at the origin, singles out the square function. -/
theorem with_one_diagonal {f : ℕ → ℂ} (F : Strict f) (h0 : f 0 = 0)
    (diag : ∃ p : ℕ, p.Prime ∧ f (p+p) + f 0 = 2*f p + 2*f p) :
    ∀ n : ℕ, f n = (n:ℂ)^2 :=
  diagonal Sift.prime_step Sift.power_step F h0 diag

theorem all_pairs (f : ℕ → ℂ) (h0 : f 0 = 0) (h1 : f 1 = 1)
    (hm : ∀ a b : ℕ, a.Coprime b → f (a*b) = f a * f b)
    (he : ∀ p q : ℕ, p.Prime → q.Prime → q ≤ p →
      f (p+q) + f (p-q) = 2 * f p + 2 * f q) :
    ∀ n : ℕ, f n = (n:ℂ)^2 := by
  apply with_one_diagonal ⟨h1,hm,fun p q hp hq h => he p q hp hq h.le⟩ h0
  exact ⟨2,Nat.prime_two,he 2 2 Nat.prime_two Nat.prime_two le_rfl⟩

end PrimeLaw
