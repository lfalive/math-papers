import Inert
import LocalFamily

/-! A finite sufficient test for a global obstruction. The preliminary
square test only rejects impossible squares. Success of a trial does not
by itself imply that an integral splitting exists. -/
namespace GaussianTrace.Family
open FiniteCheck

lemma norm_sq (x : G) : (x^2).norm = x.norm^2 := by rw [sq,sq,Zsqrtd.norm_mul]

def sqTest (u : G) : Bool :=
  let n := u.norm.natAbs.sqrt
  let b := (2*((n:ℤ)+u.re)).natAbs
  decide (n^2=u.norm.natAbs) && decide (b.sqrt^2=b)

lemma test_of_square (w : G) : sqTest (w^2) = true := by
  have hh : 2*((w.norm.natAbs:ℤ)+(w^2).re)=(2*w.re)^2 := by
    rw [Int.natCast_natAbs,abs_of_nonneg (GaussianInt.norm_nonneg w),sq,Zsqrtd.re_mul,
      Zsqrtd.norm_def]
    ring
  simp only [sqTest,norm_sq,Int.natAbs_pow,Nat.sqrt_eq',hh,decide_true,Bool.and_self]

lemma descent {D K A B w y : G} (he : y^2-4*D*w^2=K)
    (hu : A^2-4*D*B^2=1)
    (hm : w.norm ≤ (A*w-B*y).norm) (hp : w.norm ≤ (A*w+B*y).norm) :
    (2*A.norm-3)*w.norm^2 ≤ 2*(B^2*K).norm := by
  have hprod : (A*w-B*y)*(A*w+B*y)=w^2-B^2*K := by
    linear_combination w^2*hu-B^2*he
  have hsum : (A*w-B*y).norm+(A*w+B*y).norm=2*(A*w).norm+2*(B*y).norm := by
    simp only [Zsqrtd.norm_def,Zsqrtd.re_sub,Zsqrtd.im_sub,Zsqrtd.re_add,Zsqrtd.im_add]
    ring
  rw [Zsqrtd.norm_mul A] at hsum
  have h₁ := mul_nonneg (sub_nonneg.mpr hm) (sub_nonneg.mpr hp)
  have h₂ := norm_est (w^2) (B^2*K)
  rw [← hprod,Zsqrtd.norm_mul,norm_sq] at h₂
  have h₃ : 2*A.norm*w.norm ≤ (A*w-B*y).norm+(A*w+B*y).norm := by
    linarith only [hsum,GaussianInt.norm_nonneg (B*y)]
  have h₄ := mul_le_mul_of_nonneg_left h₃ (GaussianInt.norm_nonneg w)
  nlinarith only [h₁,h₂,h₄]

lemma cut {n L R C : ℤ} (h : C*n^2 ≤ R)
    (hn : 0 ≤ n) (hL : 0 ≤ L) (hC : 0 < C) (hb : R < C*(L+1)^2) : n ≤ L := by
  by_contra! hh
  have hx : L+1 ≤ n := by omega
  have hq : (L+1)^2 ≤ n^2 := by nlinarith
  exact (not_le.mpr hb) ((mul_le_mul_of_nonneg_left hq hC.le).trans h)

def obstruction (z u v r p : G) (L : ℤ) : Bool :=
  (disk L).all fun a => !(sqTest (Q z u v*a^2-u*height z u v r p*a+u^2*r))

/-- The entire test apart from the numerical comparison bounds. -/
theorem no_match {z u v r p s l : G} {L M N : ℤ}
    (he : s^2-Q z u v*l^2=1)
    (limits : 0 ≤ L ∧ 0 ≤ M ∧ 0 ≤ N)
    (hb : let D := Q z u v
          let K := u^2*discriminant D r p
          let A := s^2+D*l^2
          let B := s*l
          0 < 2*A.norm-3 ∧ 2*(B^2*K).norm < (2*A.norm-3)*(L+1)^2 ∧
          2*K.norm+2*(-(4*D)).norm*L^2 < (M+1)^2 ∧
          0 < (2*D).norm ∧ 2*M+2*(-(u*height z u v r p)).norm < (2*D).norm*(N+1))
    (test : obstruction z u v r p N = true) : ¬Match z u v r p := by
  rintro ⟨x₀,a₀,c₀,h₀,h₁⟩
  let ok := fun n : ℤ => ∃ x a c : G, Q x a c = r ∧ Q (z-x) (u-a) (v-c) = p ∧
      (coordW z u x a).norm = n
  have hl : BddBelow {n | ok n} := by
    refine ⟨0,?_⟩
    rintro _ ⟨_,_,_,_,_,rfl⟩
    exact GaussianInt.norm_nonneg _
  obtain ⟨n,⟨x,a,c,hx,hc,hn⟩,hm⟩ := Int.exists_least_of_bdd hl
    (show ∃ n, ok n from ⟨_,x₀,a₀,c₀,h₀,h₁,rfl⟩)
  let D := Q z u v
  let K := u^2*discriminant D r p
  let A := s^2+D*l^2
  let B := s*l
  let w := coordW z u x a
  let y := coordY z u v x a c
  let h := height z u v r p
  have hy : y^2-4*D*w^2=K := by
    dsimp only [y,w,D]
    rw [norm_id,polar_id,hx,hc]
    rfl
  have hy' : y=2*D*a-u*h := by
    dsimp only [y,coordY]
    rw [polar_id,hx,hc]
  have hmin (j : G) (hu : s^2-Q z u v*j^2=1) :
      w.norm ≤ ((s^2+D*j^2)*w-s*j*y).norm := by
    have hh := transport hu x a c
    dsimp only [D,w,y]
    rw [← (pell_formula z u v s j x a c).2,hn]
    exact hm _ ⟨_,_,_,hh.1.trans hx,hh.2.trans hc,rfl⟩
  have hi : A^2-4*D*B^2=1 := by
    dsimp only [A,B,D]
    linear_combination (s^2-Q z u v*l^2+1)*he
  have hplus : w.norm ≤ (A*w+B*y).norm := by
    simpa only [A,B,neg_sq,mul_neg,neg_mul,sub_neg_eq_add] using
      hmin (-l) (by rw [neg_sq]; exact he)
  obtain ⟨ha,hb₁,hb₂,hd,hb₃⟩ := hb
  have hw := cut (descent hy hi (hmin l he) hplus) (GaussianInt.norm_nonneg w)
    limits.1 ha hb₁
  have h₂ := norm_est K (-(4*D)*w^2)
  rw [show K- -(4*D)*w^2=y^2 by linear_combination -hy,norm_sq,Zsqrtd.norm_mul (-(4*D)),norm_sq w] at h₂
  have hs : w.norm^2 ≤ L^2 := by nlinarith [GaussianInt.norm_nonneg w]
  have h₃ := mul_le_mul_of_nonneg_left hs (GaussianInt.norm_nonneg (-(4*D)))
  have h₄ : y.norm^2 < (M+1)^2 := by
    change 2*K.norm+2*(-(4*D)).norm*L^2 < (M+1)^2 at hb₂
    linarith only [h₂,h₃,hb₂]
  have h₅ : y.norm ≤ M := by nlinarith [limits.2.1]
  have h₆ := norm_est y (-(u*h))
  rw [show y- -(u*h)=2*D*a by linear_combination hy',Zsqrtd.norm_mul] at h₆
  have h₇ : a.norm ≤ N := by
    by_contra! ht
    have h₈ := mul_le_mul_of_nonneg_left (show N+1≤a.norm by omega) hd.le
    change 2*M+2*(-(u*h)).norm < (2*D).norm*(N+1) at hb₃
    change (2*D).norm*(N+1) ≤ (2*D).norm*a.norm at h₈
    linarith only [h₅,h₆,h₈,hb₃]
  have bad := List.all_eq_true.mp test a (disk_mem h₇)
  have hsquare : Q z u v*a^2-u*height z u v r p*a+u^2*r=w^2 := by
    rw [← hc,← hx,← polar_id]
    dsimp only [w,coordW,Q,polar]
    ring
  simp [hsquare,test_of_square] at bad

end GaussianTrace.Family

namespace GaussianTrace.Family.Sample
open FiniteCheck

def t : G := ⟨-1,4⟩
def k : G := ⟨-1,-2⟩
def π : G := ⟨1,6⟩
def v : G := ⟨1,-1⟩
def p : G := ⟨13,10⟩
def z := t+2*k

theorem data :
    Prime π ∧ Prime (3:G) ∧ Prime p ∧ Exceptional z (2*π) v ∧
    Q z (2*π) v = ⟨23,10⟩ ∧ π*v=ρ+3-t^2-2*k*t-2*k^2 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  refine ⟨norm_prime (by decide),GaussianInt.prime_of_nat_prime_of_mod_four_eq_three 3 (by decide),
    norm_prime (by decide),⟨by decide,by decide,by decide⟩,?_⟩
  decide

theorem everywhere (I : Ideal G) (hne : I ≠ ⊥) : Congruent z (2*π) v ρ 3 I := by
  apply all_ideals (by decide) data.1 _ I hne
  rintro ⟨w,hw⟩
  have h := congrArg Zsqrtd.norm hw
  rw [Zsqrtd.norm_mul π,show π.norm=37 by decide,show (4*(t+2*k)).norm=144 by decide] at h
  omega

theorem realized : Match z (2*π) v ρ p := by
  let x : G := ⟨-3,-1⟩
  rw [show p=3+2*(k-x)*(t+(k-x)) by decide]
  exact shifted_match (by decide) ⟨⟨-1,1⟩,by decide⟩

set_option maxRecDepth 16000 in
theorem impossible : ¬ Match z (2*π) v ρ 3 := by
  have h : ¬ Match z v (2*π) ρ 3 := by
    apply no_match (s:=⟨5,1⟩) (l:=-1) (L:=432) (M:=61301) (N:=49)
    · decide
    · decide
    · decide
    · decide +kernel
  rintro ⟨x,a,c,h₁,h₂⟩
  apply h
  exact ⟨x,c,a,by rw [Q,mul_comm c];exact h₁,by rw [Q,mul_comm (v-c)];exact h₂⟩

theorem same_different :
    Q t 2 (ρ+3-t^2) = Q z (2*π) v ∧ Match t 2 (ρ+3-t^2) ρ 3 ∧
      (∀ I : Ideal G, I ≠ ⊥ → Congruent z (2*π) v ρ 3 I) ∧
      ¬ Match z (2*π) v ρ 3 ∧ Split z (2*π) v := by
  obtain ⟨x,a,c,h₁,h₂⟩ := realized
  exact ⟨by decide,original_match _ _ _,everywhere,impossible,x,a,c,h₁.symm ▸ ram_prime,
    by rw [h₂];exact data.2.2.1⟩

end GaussianTrace.Family.Sample
