import Pell

/-! Prime-index changes of lattice. This proves the local identities for all
parameters without a prime-distribution hypothesis. The class count and
the asymptotic lower bound on the second prime belong to the paper. -/
namespace GaussianTrace.Family

def Scaled (z u v r p d : G) : Prop :=
  ∃ x a c : G, Q x a c = d^2*r ∧ Q (d*z-x) (d*u-a) (d*v-c) = d^2*p

def Congruent (z u v r p : G) (I : Ideal G) : Prop :=
  ∃ x a c : G, Q x a c - r ∈ I ∧ Q (z-x) (u-a) (v-c) - p ∈ I

/-- Separate the entire π-primary component of a modulus, not just its radical. -/
private lemma blend {π d m : G} (hp : Prime π) (hc : IsCoprime π d) (hm : m ≠ 0) :
    ∃ u w : G, π*u+d*w=1 ∧ m ∣ u*w := by
  obtain ⟨k,hk,hk'⟩ := (FiniteMultiplicity.of_prime_left hp hm).exists_eq_pow_mul_and_not_dvd
  let a := π^multiplicity π m
  have h' : IsCoprime π (d*k) := hc.mul_right (hp.coprime_iff_not_dvd.mpr hk')
  have h'' : IsCoprime (π*a) (d*k) := h'.mul_left h'.pow_left
  obtain ⟨s,t,he⟩ := h''
  refine ⟨a*s,k*t,?_,s*t,?_⟩
  · linear_combination he
  · change m = a*k at hk
    conv => rhs; lhs; rw [hk]
    ring

private lemma combine {π d m u w x a c y b e q : G} (huw : π*u+d*w=1) (hd : m ∣ u*w)
    (h₁ : Q x a c = π^2*q) (h₂ : Q y b e = d^2*q) :
    m ∣ Q (u*x+w*y) (u*a+w*b) (u*c+w*e) - q := by
  let cross := 2*x*y + a*e + b*c - 2*π*d*q
  have he : Q (u*x+w*y) (u*a+w*b) (u*c+w*e)-q=u*w*cross := by
    unfold Q at *
    dsimp only [cross]
    linear_combination u^2*h₁+w^2*h₂+q*(π*u+d*w+1)*huw
  rw [he]
  exact dvd_mul_of_dvd_left hd _

theorem patch {z l v r p π d : G} (hp : Prime π) (hc : IsCoprime π d)
    (h₁ : Scaled z l v r p π) (h₂ : Scaled z l v r p d)
    (I : Ideal G) (hne : I ≠ ⊥) : Congruent z l v r p I := by
  obtain ⟨x,a,c,hx,ht⟩ := h₁
  obtain ⟨y,b,e,hy,hs⟩ := h₂
  obtain ⟨m,hm⟩ := (Submodule.isPrincipal_iff _).mp (IsPrincipalIdealRing.principal I)
  rw [Ideal.submodule_span_eq] at hm
  subst I
  obtain ⟨u,w,hw,hd⟩ := blend hp hc (show m ≠ 0 from fun h => hne (Ideal.span_singleton_eq_bot.mpr h))
  refine ⟨u*x+w*y,u*a+w*b,u*c+w*e,Ideal.mem_span_singleton.mpr ?_,
    Ideal.mem_span_singleton.mpr ?_⟩
  · exact combine hw hd hx hy
  rw [show z-(u*x+w*y)=u*(π*z-x)+w*(d*z-y) by linear_combination -z*hw,
      show l-(u*a+w*b)=u*(π*l-a)+w*(d*l-b) by linear_combination -l*hw,
      show v-(u*c+w*e)=u*(π*v-c)+w*(d*v-e) by linear_combination -v*hw]
  exact combine hw hd ht hs

variable {t k π v r p : G}

theorem same_value (h : π*v = r+p-t^2-2*k*t-2*k^2) :
    Q (t+2*k) (2*π) v = Q t 2 (r+p-t^2) ∧ Q t 2 (r+p-t^2) = 2*(r+p)-t^2 := by
  unfold Q
  constructor
  · linear_combination 2*h
  · ring

theorem original_match (t r p : G) : Match t 2 (r+p-t^2) r p := by
  exact ⟨0,1,r,by unfold Q; ring,by unfold Q; ring⟩

theorem shifted_match (h : π*v = r+p-t^2-2*k*t-2*k^2) {x : G} (hx : π ∣ r-x^2) :
    Match (t+2*k) (2*π) v r (p+2*(k-x)*(t+(k-x))) := by
  obtain ⟨c,hc⟩ := hx
  refine ⟨x,π,c,?_,?_⟩ <;> unfold Q
  · linear_combination -hc
  · linear_combination h+hc

def denom (t k π v b : G) := π + 2*(t+2*k)*b - 2*v*b^2

/-- Conjugate the original splitting by an integral intertwiner of determinant d. -/
theorem scaled_match (h : π*v = r+p-t^2-2*k*t-2*k^2) (b : G) :
    Scaled (t+2*k) (2*π) v r p (denom t k π v b) := by
  let A := π+2*b*(t+k)
  let B := 2*b
  let C := b*v-k
  refine ⟨B*r-A*C,A^2-B^2*r,r-C^2,?_,?_⟩
  · unfold Q denom
    dsimp only [A,B,C]
    ring
  · have he : p = π*v-r+t^2+2*k*t+2*k^2 := by linear_combination -h
    rw [he]
    unfold Q denom
    dsimp only [A,B,C]
    ring

theorem coprime_lifts (h : π*v = r+p-t^2-2*k*t-2*k^2)
    (hp : Prime π) (hl : ¬ π ∣ 4*(t+2*k)) :
    ∃ d : G, IsCoprime π d ∧ Scaled (t+2*k) (2*π) v r p π ∧
      Scaled (t+2*k) (2*π) v r p d := by
  have h0 := scaled_match h 0
  rw [show denom t k π v 0 = π by unfold denom; ring] at h0
  by_cases h₁ : π ∣ denom t k π v 1
  · have h₂ : ¬ π ∣ denom t k π v (-1) := by
      intro h₂
      apply hl
      rw [show 4*(t+2*k)=denom t k π v 1-denom t k π v (-1) by unfold denom; ring]
      exact dvd_sub h₁ h₂
    exact ⟨_, hp.coprime_iff_not_dvd.mpr h₂, h0, scaled_match h (-1)⟩
  exact ⟨_, hp.coprime_iff_not_dvd.mpr h₁, h0, scaled_match h 1⟩

theorem all_ideals (h : π*v = r+p-t^2-2*k*t-2*k^2)
    (hp : Prime π) (hl : ¬ π ∣ 4*(t+2*k)) (I : Ideal G) (hne : I ≠ ⊥) :
    Congruent (t+2*k) (2*π) v r p I := by
  obtain ⟨_,hc,h₁,h₂⟩ := coprime_lifts h hp hl
  exact patch hp hc h₁ h₂ I hne

end GaussianTrace.Family
