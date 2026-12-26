import Finite

/-! A necessary local condition at every inert prime, and an implication
from a single polynomial sieve problem. The existence of the progression
uses class field theory on paper. It remains an explicit Lean premise. -/
namespace GaussianTrace

def inert (D m : G) : Prop :=
  Prime m ∧ ¬m ∣ 2 ∧ ∀ t : G, ¬m ∣ t^2-D

def discriminant (D r p : G) : G := (D+r-p)^2-4*D*r

/-- No inert prime occurs to an odd exponent. -/
def Clear (D r p : G) : Prop :=
  ∀ m : G, inert D m → ∀ k : ℕ,
    m^(2*k+1) ∣ discriminant D r p → m^(2*k+2) ∣ discriminant D r p

lemma inert_vanish {D m y w : G} (hm : inert D m)
    (h : m ∣ y^2-4*D*w^2) : m ∣ y ∧ m ∣ w := by
  obtain ⟨hp,h2,hn⟩ := hm
  have hw : m ∣ w := by
    by_contra hmw
    have htw : ¬m ∣ 2*w := fun ht => (hp.dvd_or_dvd ht).elim h2 hmw
    obtain ⟨s,t,hi⟩ := hp.coprime_iff_not_dvd.mpr htw
    obtain ⟨k,hk⟩ := h
    apply hn (t*y)
    refine ⟨t^2*k-s*(1+t*(2*w))*D,?_⟩
    linear_combination t^2*hk+D*(1+t*(2*w))*hi
  refine ⟨hp.dvd_of_dvd_pow (n:=2) ?_,hw⟩
  have hh := dvd_add h (dvd_mul_of_dvd_right (dvd_pow hw (by decide : 2 ≠ 0)) (4*D))
  simpa only [sub_add_cancel] using hh

theorem inert_even {D m : G} (hm : inert D m) (k : ℕ) (y w : G)
    (h : m^(2*k+1) ∣ y^2-4*D*w^2) : m^(2*k+2) ∣ y^2-4*D*w^2 := by
  induction k generalizing y w with
  | zero =>
    obtain ⟨hy,hw⟩ := inert_vanish hm (by simpa using h : m ∣ y^2-4*D*w^2)
    exact dvd_sub (pow_dvd_pow_of_dvd hy 2)
      (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hw 2) _)
  | succ k ih =>
    obtain ⟨⟨x,rfl⟩,⟨a,rfl⟩⟩ := inert_vanish hm
      (dvd_trans (dvd_pow_self m (by omega : 2*k.succ+1 ≠ 0)) h)
    have hf : (m*x)^2-4*D*(m*a)^2=m^2*(x^2-4*D*a^2) := by ring
    rw [hf,show 2*k.succ+1=2+(2*k+1) by omega,pow_add] at h
    rw [hf,show 2*k.succ+2=2+(2*k+2) by omega,pow_add]
    obtain ⟨b,hb⟩ := h
    rw [mul_assoc (m^2) (m^(2*k+1)) b] at hb
    exact mul_dvd_mul_left _ (ih x a ⟨b,mul_left_cancel₀ (pow_ne_zero 2 hm.1.ne_zero) hb⟩)

theorem match_clear {z u v r p : G} (h : Match z u v r p) :
    Clear (Q z u v) r p := by
  intro m hm k hk
  have hu : ¬m ∣ u := by
    intro hu
    apply hm.2.2 z
    simpa only [Q,sub_add_eq_sub_sub,sub_self,zero_sub,dvd_neg] using
      (show m ∣ -(u*v) from dvd_neg.mpr (dvd_mul_of_dvd_left hu v))
  have hsq : ¬m ∣ u^2 := fun h => hu (hm.1.dvd_of_dvd_pow h)
  apply hm.1.pow_dvd_of_dvd_mul_left _ hsq
  obtain ⟨x,a,c,rfl,rfl⟩ := h
  have hi : coordY z u v x a c ^2-4*Q z u v*coordW z u x a ^2 =
      u^2*discriminant (Q z u v) (Q x a c) (Q (z-x) (u-a) (v-c)) := by
    rw [norm_id,polar_id]; rfl
  rw [← hi]
  apply inert_even hm k
  rw [hi]
  exact dvd_mul_of_dvd_right hk _

/-- The progression contains a realized value c, which need not be prime.
A local-to-global assertion, proved in the manuscript only. -/
def ProgressionCriterion : Prop :=
  ∀ z u v : G, Exceptional z u v → ¬IsSquare (Q z u v) →
    ∃ c M : G, M ≠ 0 ∧ IsCoprime M c ∧ Match z u v ρ c ∧
      ∀ p : G, M ∣ p-c → Clear (Q z u v) ρ p → Match z u v ρ p

/-- Outstanding prime-values problem. No matrix variables occur here. -/
def ClearPrime : Prop :=
  ∀ D c M : G, red D = 1 → ¬IsSquare D → 16^2 < D.norm →
    red c = 1 → M ≠ 0 → IsCoprime M c → Clear D ρ c →
      ∃ p : G, Prime p ∧ M ∣ p-c ∧ Clear D ρ p

theorem via_inert (hc : Correlation) (hp : Progression)
    (ha : ProgressionCriterion) (hs : ClearPrime) :
    ∀ z u v : G, Split z u v := by
  intro z u v
  by_cases he : Exceptional z u v
  · by_cases hq : IsSquare (Q z u v)
    · exact square_split hp he hq
    by_cases hb : (Q z u v).norm ≤ 16^2
    · exact FiniteCheck.determinant16 z u v he hb
    obtain ⟨c,M,hM,hcM,hw,ha'⟩ := ha z u v he hq
    have hd : red (Q z u v) = 1 := by
      rw [Q,map_add,red_sq,map_mul,he.1,he.2.1,zero_mul,add_zero]
    have hodd : red c = 1 := by
      obtain ⟨x,a,b,h1,h2⟩ := hw
      rw [← h2,parity he,h1,show red ρ = 0 by decide,sub_zero]
    obtain ⟨p,hp',hres,hcl⟩ := hs _ _ _ hd hq (lt_of_not_ge hb) hodd hM hcM (match_clear hw)
    obtain ⟨x,a,b,h1,h2⟩ := ha' p hres hcl
    exact ⟨x,a,b,h1.symm ▸ ram_prime,h2.symm ▸ hp'⟩
  exact regular_split hc he

end GaussianTrace
