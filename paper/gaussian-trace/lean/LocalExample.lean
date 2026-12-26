import Inert
import LocalFamily

/-! Failure of integral solvability for a prescribed prime pair.
This proof quantifies over all matrices. The finite check follows a
minimality argument using both directions of a norm-one action. -/
namespace GaussianTrace.LocalExample
open FiniteCheck

def v : G := ⟨-5,-1⟩
def p : G := ⟨-7,-2⟩
def D : G := Q 1 ρ v
def h : G := height 1 ρ v ρ p
def K : G := ρ^2*discriminant D ρ p
def s : G := ⟨5,-3⟩
def l : G := ⟨2,1⟩
def A : G := s^2+D*l^2
def B : G := s*l

theorem values : Prime ρ ∧ Prime p ∧ Exceptional 1 ρ v ∧
    D = ⟨-3,-6⟩ ∧ h = ⟨5,-3⟩ ∧ K = ⟨-12,8⟩ ∧ s^2-D*l^2=1 := by
  refine ⟨ram_prime,norm_prime (by decide),⟨by decide,by decide,by decide⟩,?_⟩; decide

lemma nsq (x : G) : (x^2).norm = x.norm^2 := by rw [sq,sq,Zsqrtd.norm_mul]

lemma quadratic_bound {w y : G} (he : y^2-4*D*w^2=K)
    (hm : w.norm ≤ (A*w-B*y).norm)
    (hp : w.norm ≤ (A*w+B*y).norm) : w.norm ≤ 37 := by
  have hprod : (A*w-B*y)*(A*w+B*y)=w^2-B^2*K := by
    have hu : A^2-4*D*B^2=1 := by decide
    linear_combination w^2*hu-B^2*he
  have hsum : (A*w-B*y).norm+(A*w+B*y).norm=2*(A*w).norm+2*(B*y).norm := by
    simp only [Zsqrtd.norm_def,Zsqrtd.re_sub,Zsqrtd.im_sub,Zsqrtd.re_add,Zsqrtd.im_add]
    ring
  rw [Zsqrtd.norm_mul A,show A.norm = 4561 by decide] at hsum
  have h1 := mul_nonneg (sub_nonneg.mpr hm) (sub_nonneg.mpr hp)
  have h2 := norm_est (w^2) (B^2*K)
  rw [← hprod,Zsqrtd.norm_mul,nsq,show (B^2*K).norm = 6011200 by decide] at h2
  have h3 : 9122*w.norm ≤ (A*w-B*y).norm+(A*w+B*y).norm := by
    linarith only [hsum,GaussianInt.norm_nonneg (B*y)]
  have h4 := mul_le_mul_of_nonneg_left h3 (GaussianInt.norm_nonneg w)
  by_contra! h
  nlinarith only [h1,h2,h4,h]

lemma parameter_bound {w y a : G} (he : y^2-4*D*w^2=K) (hy : y=2*D*a-ρ*h)
    (hw : w.norm ≤ 37) : a.norm ≤ 17 := by
  have hw' := GaussianInt.norm_nonneg w
  have h1 := norm_est K (-(4*D)*w^2)
  rw [show K- -(4*D)*w^2=y^2 by linear_combination -he,nsq,Zsqrtd.norm_mul,nsq,
      show K.norm = 208 by decide,show (-(4*D)).norm = 720 by decide] at h1
  have h2 : y.norm ≤ 1410 := by nlinarith only [h1,hw,hw']
  have h3 := norm_est y (-(ρ*h))
  rw [show y- -(ρ*h)=2*D*a by linear_combination hy,Zsqrtd.norm_mul,
      show (2*D).norm = 180 by decide,show (-(ρ*h)).norm = 68 by decide] at h3
  linarith only [h2,h3]

def small : Bool :=
  let right := (disk 17).map fun a => (2*D*a-ρ*h)^2
  (disk 37).all fun w => right.all fun y => decide (y ≠ K+4*D*w^2)

set_option maxRecDepth 16000 in
private theorem small_check : small = true := by decide +kernel

theorem impossible : ¬Match 1 ρ v ρ p := by
  rintro ⟨x₀,a₀,c₀,h₀,h₁⟩
  let ok := fun n : ℤ => ∃ x a c : G, Q x a c = ρ ∧ Q (1-x) (ρ-a) (v-c) = p ∧
      (coordW 1 ρ x a).norm = n
  have hb : BddBelow {n | ok n} := by
    refine ⟨0,?_⟩
    rintro _ ⟨_,_,_,_,_,rfl⟩
    exact GaussianInt.norm_nonneg _
  obtain ⟨n,⟨x,a,c,hx,hc,hn⟩,hm⟩ := Int.exists_least_of_bdd hb
    (show ∃ n, ok n from ⟨_,x₀,a₀,c₀,h₀,h₁,rfl⟩)
  let w := coordW 1 ρ x a
  let y := coordY 1 ρ v x a c
  have he : y^2-4*D*w^2=K := by
    dsimp only [y,w,D]
    rw [norm_id,polar_id,hx,hc]
    rfl
  have hy : y=2*D*a-ρ*h := by
    dsimp only [y,coordY]
    rw [polar_id,hx,hc]
    rfl
  have hmin (j : G) (hu : s^2-Q 1 ρ v*j^2=1) :
      w.norm ≤ ((s^2+D*j^2)*w-s*j*y).norm := by
    have hh := transport hu x a c
    dsimp only [D,w,y]
    rw [← (pell_formula 1 ρ v s j x a c).2,hn]
    exact hm _ ⟨_,_,_,hh.1.trans hx,hh.2.trans hc,rfl⟩
  have hw : w.norm ≤ 37 := by
    apply quadratic_bound he (hmin l (by decide))
    simpa only [A,B,neg_sq,mul_neg,neg_mul,sub_neg_eq_add] using hmin (-l) (by decide)
  have ha := parameter_bound he hy hw
  have H := List.all_eq_true.mp small_check w (disk_mem hw)
  have HH := List.all_eq_true.mp H ((2*D*a-ρ*h)^2) (List.mem_map.mpr ⟨a,disk_mem ha,rfl⟩)
  apply of_decide_eq_true HH
  rw [← hy]
  linear_combination he

/-- A rational solution with denominator a unit at any prescribed prime. -/
theorem everywhere (m : G) (hm : Prime m) :
    ∃ d x a c : G, ¬m ∣ d ∧ Q x a c = d^2*ρ ∧
      Q (d-x) (d*ρ-a) (d*v-c) = d^2*p := by
  by_cases h3 : m ∣ 3
  · have h5 : ¬m ∣ 5 := by
      intro hd
      apply hm.not_isUnit
      apply isUnit_of_dvd_one
      simpa only [show (2:G)*3-5=1 by decide] using
        dvd_sub (dvd_mul_of_dvd_right h3 2) hd
    exact ⟨5,⟨-3,1⟩,⟨-4,3⟩,⟨1,-7⟩,h5,by decide,by decide⟩
  exact ⟨3,⟨2,2⟩,⟨0,1⟩,⟨1,-9⟩,h3,by decide,by decide⟩

theorem no_inert_obstruction : Clear D ρ p := by
  intro m hm k hk
  have hd := dvd_trans (dvd_pow_self m (by omega : 2*k+1 ≠ 0)) hk
  rw [show discriminant D ρ p = 1^2-D by decide] at hd
  exact (hm.2.2 1 hd).elim

theorem modulo_every_ideal (I : Ideal G) (hne : I ≠ ⊥) :
    ∃ x a c : G, Q x a c - ρ ∈ I ∧ Q (1-x) (ρ-a) (v-c) - p ∈ I := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hp : Prime (3:G) := GaussianInt.prime_of_nat_prime_of_mod_four_eq_three 3 (by decide)
  have hc : IsCoprime (3:G) 5 := ⟨2,-1,by decide⟩
  exact Family.patch hp hc (z:=1) (l:=ρ) (v:=v) (r:=ρ) (p:=p)
    ⟨⟨2,2⟩,⟨0,1⟩,⟨1,-9⟩,by decide,by decide⟩
    ⟨⟨-3,1⟩,⟨-4,3⟩,⟨1,-7⟩,by decide,by decide⟩ I hne

theorem other_pair : Prime (⟨-2,-1⟩:G) ∧ Match 1 ρ v ρ ⟨-2,-1⟩ := by
  exact ⟨norm_prime (by decide),-3,⟨0,-1⟩,⟨-1,-8⟩,by decide,by decide⟩

end GaussianTrace.LocalExample
