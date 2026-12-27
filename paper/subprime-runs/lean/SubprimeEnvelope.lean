import SubprimeModThree

/-!
Ten positive linear forms indexed by signed pairs of residues modulo 3.
The finite test works directly with integral coefficients. A row is either
dominated at both endpoints of the cone or lies below a convex combination of two rows.
-/
namespace SubprimeIndependent.Envelope

abbrev V := ℕ × ℕ

def dot (f x : V) := f.1*x.1 + f.2*x.2

def smul (n : ℕ) (x : V) : V := (n*x.1,n*x.2)

lemma dot_smul (n : ℕ) (f x : V) : dot (smul n f) x = n * dot f x := by
  simp only [dot,smul]
  ring

def atMost (f g : V) : Bool := 2*f.1 + f.2 ≤ 2*g.1 + g.2 && f.2 ≤ g.2

def below (f g h : V) : Bool :=
  g.1 < f.1 && f.1 < h.1 &&
    (h.1 - g.1) * f.2 ≤ (h.1 - f.1) * g.2 + (f.1 - g.1) * h.2

lemma atMost_ok {f g x : V} (hc : x.1 ≤ 2*x.2) (hf : atMost f g) : dot f x ≤ dot g x := by
  simp only [atMost, Bool.and_eq_true, decide_eq_true_eq] at hf
  have h (a : V) : 2*dot a x = (2*a.1+a.2)*x.1 + a.2*(2*x.2-x.1) := by
    have hh := Nat.sub_add_cancel hc
    unfold dot
    symm
    linear_combination (norm := ring) a.2 * hh
  apply Nat.le_of_mul_le_mul_left _ (show (0:ℕ)<2 by decide)
  rw [h,h]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ hf.1) (Nat.mul_le_mul_right _ hf.2)

lemma below_ok {f g h x : V} {B : ℕ} (hf : below f g h)
    (hg : dot g x ≤ B) (hh : dot h x ≤ B) : dot f x ≤ B := by
  simp only [below, Bool.and_eq_true, decide_eq_true_eq] at hf
  obtain ⟨⟨hgf,hfh⟩,h2⟩ := hf
  let a := h.1 - f.1
  let b := f.1 - g.1
  have ha : h.1 = a + f.1 := by dsimp [a]; omega
  have hb : f.1 = b + g.1 := by dsimp [b]; omega
  have hs : h.1 - g.1 = a + b := by omega
  have h1 : (a+b) * f.1 = a*g.1 + b*h.1 := by rw [ha,hb]; ring
  rw [hs] at h2
  apply Nat.le_of_mul_le_mul_left _ (show 0 < a+b by omega)
  calc
    _ = (a+b)*f.1*x.1 + (a+b)*f.2*x.2 := by unfold dot; ring
    _ ≤ (a*g.1 + b*h.1)*x.1 + (a*g.2 + b*h.2)*x.2 := by
      rw [h1]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ h2) _
    _ = a*dot g x + b*dot h x := by unfold dot; ring
    _ ≤ a*B + b*B := Nat.add_le_add (Nat.mul_le_mul_left a hg) (Nat.mul_le_mul_left b hh)
    _ = _ := by ring

structure Rows where
  x : V
  y : V
  z : V

def Rows.eval (U : Rows) (a : V) := max (dot U.x a) (max (dot U.y a) (dot U.z a))

def verify (f : V) (U : Rows) (n : ℕ) : Bool :=
  let g := smul n U.x
  let h := smul n U.y
  let l := smul n U.z
  atMost f g || atMost f h || atMost f l || below f g h || below f h l

lemma verify_ok {f : V} {U : Rows} {n : ℕ} (hv : verify f U n) (a : V) (hc : a.1 ≤ 2*a.2) :
    dot f a ≤ n * U.eval a := by
  have hg : dot (smul n U.x) a ≤ n * U.eval a := by
    rw [dot_smul]
    exact Nat.mul_le_mul_left n (le_max_left ..)
  have hh : dot (smul n U.y) a ≤ n * U.eval a := by
    rw [dot_smul]
    exact Nat.mul_le_mul_left n (le_max_of_le_right (le_max_left ..))
  have hl : dot (smul n U.z) a ≤ n * U.eval a := by
    rw [dot_smul]
    exact Nat.mul_le_mul_left n (le_max_of_le_right (le_max_right ..))
  simp only [verify, Bool.or_eq_true] at hv
  rcases hv with (((h|h)|h)|h)|h
  · exact (atMost_ok hc h).trans hg
  · exact (atMost_ok hc h).trans hh
  · exact (atMost_ok hc h).trans hl
  · exact below_ok h hg hh
  · exact below_ok h hh hl

def rows (z : V) : Rows :=
  if z.2 = 0 then
    ⟨(254760000000,1159600000000),(642944000000,1099657000000),(643201594450,1099388879979)⟩
  else if z.1 = 0 then
    ⟨(649044473364,1093350000000),(649044473364,1093350000000),(649044473364,1093350000000)⟩
  else if z.1 = z.2 then
    ⟨(257180000000,1137430000000),(722690484642,1004212705543),(726208734813,1000000000000)⟩
  else
    ⟨(428630000000,1308880000000),(547468309293,1200000000000),(550640000000,1194140000000)⟩

def scale : ℕ := 10^9

def cost (h : ℕ) := if h = 0 then 592870942 else if h = 1 then 1355173946 else 2684855274

def residue (x : V) : V := (x.1%3, x.2%3)

def potential (x : V) := (rows (residue x)).eval x

def first (f : V) : V := (f.2,2*f.1+f.2)

def second (u v : ℕ) (f : V) : V := (v*f.1+f.2, v*f.1+(1+u)*f.2)

def rowAt (u v k : ℕ) (f : V) := smul scale (second u v ((first^[k]) f))

def pick (r code : ℕ) : V :=
  if r = 0 then (3,code)
  else if code = 0 then (1,r)
  else if code = 1 then (5,3-r)
  else (7,r)

def modAvg (z : V) : V := (z.2, (2*((z.1+z.2)%3))%3)

def isOne (u : ℕ) := if u = 1 then 1 else 0

def test (z : V) (i j k : ℕ) : Bool :=
  let c := pick ((z.1+z.2)%3) i
  let d := pick ((z.2+c.2)%3) j
  let U := rows z
  let R := rows ((modAvg^[k]) (c.2,d.2))
  let n := 2^k * (c.1*d.1) * cost (isOne c.1 + isOne d.1)
  let check := fun f => verify (rowAt c.1 d.1 k f) U n
  check R.x && check R.y && check R.z

def entry (x y : ℕ) : Bool :=
  (List.range 3).all fun i => (List.range 3).all fun j =>
    (List.range 6).all fun k => test (x,y) i j (k+1)

set_option maxHeartbeats 2000000 in
theorem table_ok (x y : ℕ) (hx : x < 3) (hy : y < 3) (hne : x ≠ 0 ∨ y ≠ 0) :
    entry x y := by
  interval_cases x <;> interval_cases y
  · omega
  all_goals decide +kernel

#print axioms table_ok
#print axioms verify_ok

end SubprimeIndependent.Envelope
