import Square

/-! Keeping both negative determinants fixed in the identity residue class. -/
namespace GaussianTrace

def Match (z u v r p : G) : Prop :=
  ∃ x a c : G, Q x a c = r ∧ Q (z-x) (u-a) (v-c) = p

def height (z u v r p : G) := Q z u v + r - p
def polar (z u v x a c : G) := 2*z*x + u*c + v*a
def coordY (z u v x a c : G) := 2*Q z u v*a-u*polar z u v x a c
def coordW (z u x a : G) := u*x-z*a

def Cone (z u v r p : G) : Prop :=
  let D := Q z u v
  let h := height z u v r p
  ∃ y w a x c : G, y^2-4*D*w^2=u^2*(h^2-4*D*r) ∧
    y+u*h=2*D*a ∧ w+z*a=u*x ∧ h-2*z*x-v*a=u*c

lemma polar_id (z u v x a c : G) :
    polar z u v x a c = height z u v (Q x a c) (Q (z-x) (u-a) (v-c)) := by
  unfold polar height Q
  ring

lemma norm_id (z u v x a c : G) :
    coordY z u v x a c ^2-4*Q z u v*coordW z u x a ^2 =
      u^2*(polar z u v x a c ^2-4*Q z u v*Q x a c) := by
  unfold coordY coordW polar Q
  ring

theorem cone_iff {z u v : G} (hu : u ≠ 0) (hd : Q z u v ≠ 0) (r p : G) :
    Match z u v r p ↔ Cone z u v r p := by
  constructor
  · rintro ⟨x,a,c,rfl,rfl⟩
    refine ⟨coordY z u v x a c, coordW z u x a,a,x,c,?_,?_,?_,?_⟩
    · rw [← polar_id,norm_id]
    · rw [← polar_id]
      unfold coordY
      ring
    · unfold coordW
      ring
    · rw [← polar_id]
      unfold polar
      ring
  · rintro ⟨y,w,a,x,c,hn,hy,hw,hc⟩
    have hi : polar z u v x a c = height z u v r p := by
      unfold polar
      linear_combination -hc
    have hy' : y = coordY z u v x a c := by
      unfold coordY
      rw [hi]
      linear_combination hy
    have hw' : w = coordW z u x a := by unfold coordW; linear_combination hw
    rw [hy',hw',norm_id,hi] at hn
    have hq : Q x a c = r := by
      have e := mul_left_cancel₀ (pow_ne_zero 2 hu) hn
      apply mul_left_cancel₀ (mul_ne_zero (show (4:G) ≠ 0 by decide) hd)
      linear_combination -e
    rw [polar_id,hq] at hi
    exact ⟨x,a,c,hq,by unfold height at hi; linear_combination -hi⟩

theorem exceptional_iff {z u v : G} (he : Exceptional z u v) (hs : ¬IsSquare (Q z u v)) :
    Split z u v ↔ ∃ r p : G, Associated ρ r ∧ Prime p ∧ Cone z u v r p := by
  have hu : u ≠ 0 := by intro h; apply hs; exact ⟨z,by simp [Q,h,sq]⟩
  have hd : Q z u v ≠ 0 := by intro h; apply hs; exact ⟨0,by simp [h]⟩
  rw [forced he]
  constructor
  · rintro ⟨x,a,c,h,k⟩
    exact ⟨_,_,h,k,(cone_iff hu hd _ _).mp ⟨x,a,c,rfl,rfl⟩⟩
  · rintro ⟨r,p,h,k,H⟩
    obtain ⟨x,a,c,rfl,rfl⟩ := (cone_iff hu hd _ _).mpr H
    exact ⟨x,a,c,h,k⟩

def nx (z u v s l x a c : G) :=
  diag (s+l*z) (l*u) (l*v) (s-l*z) x a c
def na (z u _v s l x a c : G) :=
  upper (s+l*z) (l*u) x a c
def nc (z _u v s l x a c : G) :=
  lower (l*v) (s-l*z) x a c

lemma pell_det {z u v s l : G} (he : s^2 - Q z u v*l^2 = 1) :
    (s+l*z)*(s-l*z)-(l*u)*(l*v)=1 := by
  unfold Q at he
  linear_combination he

theorem transport {z u v s l : G} (he : s^2 - Q z u v*l^2 = 1) (x a c : G) :
    let x' := nx z u v s l x a c
    let a' := na z u v s l x a c
    let c' := nc z u v s l x a c
    Q x' a' c' = Q x a c ∧
    Q (z-x') (u-a') (v-c') = Q (z-x) (u-a) (v-c) := by
  dsimp only [nx,na,nc]
  refine ⟨q_conj (pell_det he) x a c,?_⟩
  rw [← q_conj (pell_det he) (z-x) (u-a) (v-c)]
  unfold Q at he
  congr 1
  · unfold diag
    linear_combination -z*he
  · unfold upper
    linear_combination -u*he
  · unfold lower
    linear_combination -v*he

theorem pell_formula (z u v s l x a c : G) :
    let x' := nx z u v s l x a c
    let a' := na z u v s l x a c
    let c' := nc z u v s l x a c
    let D := Q z u v
    let y := coordY z u v x a c
    let w := coordW z u x a
    coordY z u v x' a' c' = (s^2+D*l^2)*y-4*D*s*l*w ∧
    coordW z u x' a' = (s^2+D*l^2)*w-s*l*y := by
  dsimp only [nx,na,nc,coordY,coordW,diag,upper,lower,Q,polar]
  constructor <;> ring


/-- A local obstruction which does not require computing the unit group. -/
theorem obstruct {z u v r p : G} (hu : u ≠ 0) (hd : Q z u v ≠ 0) (m : G)
    (local_test : ∀ y w : G, m ∣ y^2-4*Q z u v*w^2 → m ∣ y ∧ m ∣ w)
    (h₁ : m ∣ u^2*(height z u v r p ^2-4*Q z u v*r))
    (h₂ : ¬ m^2 ∣ u^2*(height z u v r p ^2-4*Q z u v*r)) : ¬Match z u v r p := by
  intro hm
  obtain ⟨y,w,_,_,_,he,_⟩ := (cone_iff hu hd r p).mp hm
  rw [← he] at h₁ h₂
  obtain ⟨hy,hw⟩ := local_test y w h₁
  exact h₂ (dvd_sub (pow_dvd_pow_of_dvd hy 2)
    (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hw 2) _))

def mirror : G := ⟨1,-1⟩
def rejected : G := ⟨1,2⟩

theorem example_pos : Prime ρ ∧ Prime (3:G) ∧ Match 1 ρ mirror ρ 3 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  refine ⟨ram_prime,?_,0,1,ρ,by decide,by decide⟩
  exact GaussianInt.prime_of_nat_prime_of_mod_four_eq_three 3 (by decide)

def mod25 : G →+* ZMod 25 := Zsqrtd.lift ⟨7,by decide⟩

theorem example_neg : ¬ Match 1 ρ mirror ρ rejected := by
  intro hm
  obtain ⟨y,w,_,_,_,he,_⟩ := (cone_iff (z:=1) (u:=ρ) (v:=mirror)
    (by decide) (by decide) _ _).mp hm
  have h := congrArg mod25 he
  rw [show mod25 (ρ^2*(height 1 ρ mirror ρ rejected ^2-4*Q 1 ρ mirror*ρ)) = 5 by decide,
      map_sub,map_mul,map_pow,map_pow,
      show mod25 (4*Q 1 ρ mirror) = 12 by decide] at h
  have hg : ∀ a b : ZMod 25, a^2-12*b^2 ≠ 5 := by decide +kernel
  exact hg _ _ h


theorem rejected_prime : Prime rejected := by
  apply UniqueFactorizationMonoid.irreducible_iff_prime.mp
  refine ⟨mt Zsqrtd.norm_eq_one_iff.mpr (by decide),?_⟩
  intro x y he
  have hn : x.norm.natAbs * y.norm.natAbs = 5 := by
    rw [← Int.natAbs_mul,← Zsqrtd.norm_mul,← he]
    decide
  have hp : Prime (5:ℕ) := Nat.prime_iff.mp (by decide)
  simpa [← Zsqrtd.norm_eq_one_iff] using hp.irreducible.isUnit_or_isUnit hn.symm

/-- Simultaneous parameterization for moving the lower entry in a fixed slice. -/
theorem slice_formula (z u v t s : G) :
    let a := ρ-t^2
    let x := t+a*s
    let c := 1-2*t*s-a*s^2
    Q x a c = ρ ∧ Q (z-x) (u-a) (v-c) =
      u*a*s^2+2*(u*t-z*a)*s+z^2+ρ-2*z*t-u+(u-a)*v := by
  dsimp only [Q]
  constructor <;> ring

theorem quadratic_split {z u v k t : G}
    (h : Prime (shear z v u k*t^2-2*(z-k*v)*t+(z-k*v)^2+
      (shear z v u k-1)*(v-ρ))) : Split z u v := by
  apply transpose
  apply lift_shear (k:=k)
  apply transpose
  refine ⟨t,1,ρ-t^2,by simpa [Q] using ram_prime,?_⟩
  convert h using 1
  unfold Q
  ring

def Remainder : Prop :=
  ∀ z u v : G, Exceptional z u v → ¬ IsSquare (Q z u v) →
    ∃ r p : G, Associated ρ r ∧ Prime p ∧ Cone z u v r p

theorem full_iff (hc : Correlation) (hp : Progression) :
    (∀ z u v : G, Split z u v) ↔ Remainder := by
  constructor
  · intro h z u v he hs
    exact (exceptional_iff he hs).mp (h z u v)
  intro h z u v
  by_cases he : Exceptional z u v
  · by_cases hs : IsSquare (Q z u v)
    · exact square_split hp he hs
    exact (exceptional_iff he hs).mpr (h z u v he hs)
  exact regular_split hc he

end GaussianTrace
