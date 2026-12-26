import Bounded

/-! Kernel-checked determinant range. All tests operate on exact integers.
Only the smaller range in this file is covered by the finite Lean proof. -/
namespace GaussianTrace.FiniteCheck

def threshold (n : ℕ) := if n < 4 then 1 else if n < 16 then 3 else if n < 256 then 15 else 63

def quick (n : ℕ) : Bool :=
  decide (2 ≤ n) && decide (n < (threshold n+1)^2) && (n.gcd (Nat.factorial (threshold n)) == 1)

lemma quick_prime {n : ℕ} (h : quick n = true) : n.Prime := by
  simp only [quick,Bool.and_eq_true,decide_eq_true_iff,beq_iff_eq] at h
  obtain ⟨⟨ha,hb⟩,hc⟩ := h
  have hd := (Nat.coprime_factorial_iff (n:=threshold n) (m:=n) (by omega)).mp hc
  by_contra hn
  have hu := Nat.minFac_sq_le_self (by omega) hn
  have hv : (threshold n+1)^2 ≤ n.minFac^2 := by gcongr;omega
  omega

lemma norm_prime {p : G} (h : quick p.norm.natAbs = true) : Prime p := by
  have hn := quick_prime h
  apply UniqueFactorizationMonoid.irreducible_iff_prime.mp
  refine ⟨mt Zsqrtd.norm_eq_one_iff.mpr hn.ne_one,?_⟩
  intro x y he
  have hh := (Nat.prime_iff.mp hn).irreducible.isUnit_or_isUnit
    (show p.norm.natAbs = x.norm.natAbs*y.norm.natAbs by
      rw [he,Zsqrtd.norm_mul,Int.natAbs_mul])
  simpa [← Zsqrtd.norm_eq_one_iff] using hh

def radius (B : ℕ) : List G :=
  (((List.range (2*B+1)).flatMap fun (x : ℕ) =>
    (List.range (2*B+1)).map fun (y : ℕ) => (⟨(x:ℤ)-B,(y:ℤ)-B⟩:G)))

lemma radius_mem {B : ℕ} {z : G} (h : z.norm ≤ (B:ℤ)^2) : z ∈ radius B := by
  have hb : (0:ℤ) ≤ B := by positivity
  rw [Zsqrtd.norm_def] at h
  have h₁ : -(B:ℤ) ≤ z.re ∧ z.re ≤ B := by
    constructor <;> nlinarith [sq_nonneg z.im]
  have h₂ : -(B:ℤ) ≤ z.im ∧ z.im ≤ B := by
    constructor <;> nlinarith [sq_nonneg z.re]
  simp only [radius,List.mem_flatMap,List.mem_map]
  refine ⟨(z.re+B).toNat,?_,(z.im+B).toNat,?_,Zsqrtd.ext (by dsimp;omega) (by dsimp;omega)⟩
  · exact List.mem_range.mpr (by omega)
  exact List.mem_range.mpr (by omega)

def units : List (G × G) :=
  [(1,1),(⟨0,1⟩,⟨0,-1⟩),(-1,-1),(⟨0,-1⟩,⟨0,1⟩)]

def starts : List G :=
  [0,-1,⟨0,-1⟩,⟨0,1⟩,1,⟨-1,-1⟩,⟨-1,1⟩,⟨1,-1⟩,⟨1,1⟩,-2,⟨0,-2⟩,⟨0,2⟩,2]

def attempt (z u v : G) : Bool :=
  starts.any fun x => units.any fun a =>
    quick (Q (z-x) (u-a.1) (v-a.2*(ρ-x^2))).norm.natAbs

theorem attempt_correct {z u v : G} (h : attempt z u v = true) : Split z u v := by
  simp only [attempt,List.any_eq_true] at h
  obtain ⟨x,_,a,ha,hp⟩ := h
  have hu : a.1*a.2=1 := by
    simp only [units,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl|rfl <;> decide
  refine ⟨x,a.1,a.2*(ρ-x^2),?_,norm_prime hp⟩
  rw [Q,← mul_assoc,hu,one_mul,add_sub_cancel]
  exact ram_prime

def quad (z : G) : Bool := decide (0 < z.re ∧ 0 ≤ z.im)

def evenB (z : G) : Bool := decide ((z.re+z.im)%2 = 0)

lemma even_iff (z : G) : evenB z ↔ red z = 0 := by
  rw [evenB,decide_eq_true_eq,← Int.dvd_iff_emod_eq_zero]
  change _ ↔ (z.re : ZMod 2) + (z.im : ZMod 2)*1 = 0
  rw [mul_one,← Int.cast_add,ZMod.intCast_zmod_eq_zero_iff_dvd]
  rfl

def disk (B : ℤ) := (radius (B.toNat.sqrt+1)).filter fun v => decide (v.norm ≤ B)
lemma disk_mem {B : ℤ} {v : G} (h : v.norm ≤ B) : v ∈ disk B := by
  apply List.mem_filter.mpr
  refine ⟨radius_mem ?_,decide_eq_true h⟩
  have hh : B.toNat < (B.toNat.sqrt+1)^2 := by
    rw [sq]
    exact Nat.lt_succ_sqrt _
  exact_mod_cast (show v.norm ≤ ((↑((B.toNat.sqrt+1)^2 : ℕ)):ℤ) by omega)

def cap (B : ℤ) (z u : G) : ℤ :=
  if u.norm = 0 then 2*z.norm else (4*B^2)/u.norm

def check (B : ℤ) : Bool :=
  (disk B).all fun z =>
   if quad z && !evenB z then
    (disk (2*B)).all fun u =>
     if evenB u && (decide (u.norm = 0) || (quad u && decide (2*z.norm ≤ u.norm))) then
       (disk (cap B z u)).all fun v =>
        if evenB v && decide (u.norm ≤ v.norm) && decide ((Q z u v).norm ≤ B^2)
        then attempt z u v else true
     else true
   else true

theorem sound {B : ℤ} (hb : 0 ≤ B) (hc : check B = true) :
    ∀ z u v : G, Exceptional z u v → (Q z u v).norm ≤ B^2 → Split z u v := by
  apply (normalized_iff _).mpr
  intro z u v hr hz hu
  obtain ⟨hz',hu',hh⟩ := region_bounds hb hr
  obtain ⟨⟨h₁,h₂,h₃⟩,hn,_⟩ := hr
  have hZ : (quad z && !evenB z) = true := by
    have h' : ¬ evenB z = true := by rw [even_iff,h₁];decide
    simp [quad,show 0 < z.re ∧ 0 ≤ z.im from hz,h']
  have hu0 : u.norm = 0 ↔ u = 0 := GaussianInt.norm_eq_zero
  have hU : (evenB u && (decide (u.norm = 0) || (quad u && decide (2*z.norm ≤ u.norm)))) = true := by
    rw [Bool.and_eq_true,even_iff]
    refine ⟨h₂,?_⟩
    simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,quad,hu0]
    rcases hh with h|h
    · exact Or.inl h.1
    exact Or.inr ⟨hu.resolve_left h.1,h.2.1⟩
  have hv : v.norm ≤ cap B z u ∧ u.norm ≤ v.norm := by
    unfold cap
    rcases hh with ⟨h,k⟩|⟨h,_,k,l⟩
    · rw [ite_eq_left (hu0.mpr h),h,Zsqrtd.norm_zero]
      exact ⟨k,GaussianInt.norm_nonneg _⟩
    rw [ite_eq_right (mt hu0.mp h)]
    exact ⟨(Int.le_ediv_iff_mul_le (GaussianInt.norm_pos.mpr h)).mpr
      (by rwa [mul_comm]),k⟩
  have hV : (evenB v && decide (u.norm ≤ v.norm) && decide ((Q z u v).norm ≤ B^2)) = true :=
    by simp [even_iff,h₃,hv.2,hn]
  unfold check at hc
  have hx := List.all_eq_true.mp hc z (disk_mem hz')
  simp only [hZ,ite_true] at hx
  have hy := List.all_eq_true.mp hx u (disk_mem hu')
  simp only [hU,ite_true] at hy
  have ht := List.all_eq_true.mp hy v (disk_mem hv.1)
  simp only [hV,ite_true] at ht
  exact attempt_correct ht

set_option maxRecDepth 16000 in
private theorem range16 : check 16 = true := by decide +kernel

theorem determinant16 :
    ∀ z u v : G, Exceptional z u v → (Q z u v).norm ≤ 16^2 → Split z u v :=
  sound (by decide) range16

end GaussianTrace.FiniteCheck
