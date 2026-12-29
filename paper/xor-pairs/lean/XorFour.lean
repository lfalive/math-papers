import XorMoves

/-! Two changes of position on each side of a common intermediate pair. -/
namespace XorPaths
open XorMoves

variable {A : Finset ℕ} {b : ℕ}

def two (A : Finset ℕ) (b : ℕ) (p q : ℕ × ℕ) :=
  ∃ m, step A b p m ∧ step A b m q

def four (A : Finset ℕ) (b : ℕ) (p q : ℕ × ℕ) :=
  ∃ m, two A b p m ∧ two A b m q

theorem two_flip {u v z t : ℕ} (h : two A b (v,u) (t,z)) :
    two A b (u,v) (z,t) := by
  obtain ⟨⟨a,c⟩,⟨d,hd,he⟩,e,he',hf⟩ := h
  exact ⟨(c,a),⟨d,hd,congrArg Prod.swap he⟩,e,he',congrArg Prod.swap hf⟩

theorem align {x y z t : ℕ} (hz : z∈A) (ht : t∈A) (hx : x<2^b) (hz' : z<2^b)
    (he : x^^^y=z^^^t) : step A b (x,y) (z,t) := by
  refine ⟨x^^^z,Nat.xor_lt_two_pow hx hz',?_⟩
  have h : y^^^(x^^^z)=t := by
    rw [←Nat.xor_assoc,Nat.xor_comm y x,he,Nat.xor_comm z t,xor_cancel_right]
  simp [f,h,hz,ht]

theorem change {u w v : ℕ} (hv : v∈A) (hw' : w<2^b) (hv' : v<2^b)
    (h : u^^^(w^^^v)∉A) : step A b (u,w) (u,v) := by
  exact ⟨w^^^v,Nat.xor_lt_two_pow hw' hv',by simp [f,h,hv]⟩

theorem out_two {x y u v : ℕ} (hb : ∀ q∈A,q<2^b) (hx : x∈A) (hu : u∈A) (hv : v∈A)
    (hp : u^^^(x^^^y)∈A) (hn : v^^^(x^^^y)∉A) : two A b (x,y) (u,v) := by
  have h1 := align (y:=y) hu hp (hb x hx) (hb u hu) (xor_cancel u (x^^^y)).symm
  have hh : u^^^((u^^^(x^^^y))^^^v)=v^^^(x^^^y) := by
    rw [←Nat.xor_assoc u (u^^^(x^^^y)) v,xor_cancel,Nat.xor_comm]
  exact ⟨_,h1,change hv (hb _ hp) (hb _ hv) (by rw [hh]; exact hn)⟩

theorem in_two {u v z t : ℕ} (hb : ∀ q∈A,q<2^b) (hu : u∈A) (hv : v∈A) (hz : z∈A) (ht : t∈A)
    (hp : u^^^(z^^^t)∈A) (hn : v^^^(z^^^t)∉A) : two A b (u,v) (z,t) := by
  have hh : u^^^(v^^^(u^^^(z^^^t)))=v^^^(z^^^t) := by
    rw [xor_swap v u (z^^^t),xor_cancel u]
  have h1 := change (u:=u) hp (hb _ hv) (hb _ hp) (by rw [hh]; exact hn)
  exact ⟨_,h1,align hz ht (hb _ hu) (hb _ hz) (xor_cancel u (z^^^t))⟩

theorem four_reach {p q : ℕ × ℕ} (h : four A b p q) : R A b p q := by
  obtain ⟨m,⟨u,a,c⟩,v,d,e⟩ := h
  exact (((Relation.ReflTransGen.single a).tail c).tail d).tail e

#print axioms two_flip
#print axioms out_two
#print axioms in_two
#print axioms four_reach

theorem connect {x y z t : ℕ} (hb : ∀ q∈A,q<2^b)
    (hx : x∈A) (hy : y∈A) (hz : z∈A) (ht : t∈A)
    (h : ∃ c∈A, c^^^(x^^^y)∉A) (g : ∃ w∈A, w^^^(z^^^t)∉A) :
    four A b (x,y) (z,t) := by
  obtain ⟨c,hc,pc⟩ := h
  obtain ⟨w,hw,qw⟩ := g
  obtain ⟨u,hu,v,hv,pu,pv,hq⟩ := cross_status A
    (fun a => a^^^(x^^^y)∈A) (fun a => a^^^(z^^^t)∈A) x c z w hx hc hz hw
    (by rwa [xor_cancel]) pc (by rwa [xor_cancel]) qw
  refine ⟨(u,v),out_two hb hx hu hv pu pv,?_⟩
  rcases hq with ⟨hqu,hqv⟩|⟨hqu,hqv⟩
  · exact in_two hb hu hv hz ht hqu hqv
  apply two_flip
  apply in_two hb hv hu ht hz
  · rwa [Nat.xor_comm t z]
  rwa [Nat.xor_comm t z]

theorem four_moves (hb : ∀ q∈A,q<2^b)
    (hnp : ∀ d<2^b, d≠0 → ∃ w∈A, w^^^d∉A)
    {x y z t : ℕ} (hx : x∈A) (hy : y∈A) (hz : z∈A) (ht : t∈A)
    (hxy : x≠y) (hzt : z≠t) : four A b (x,y) (z,t) := by
  have hne (a c : ℕ) (h : a≠c) : a^^^c≠0 := by
    intro he
    apply h
    rw [←xor_cancel a c,he,Nat.xor_zero]
  exact connect hb hx hy hz ht
    (hnp (x^^^y) (Nat.xor_lt_two_pow (hb _ hx) (hb _ hy)) (hne x y hxy))
    (hnp (z^^^t) (Nat.xor_lt_two_pow (hb _ hz) (hb _ ht)) (hne z t hzt))

def FourConnected (A : Finset ℕ) (b : ℕ) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, ∀ t ∈ A, x ≠ y → z ≠ t → four A b (x,y) (z,t)

theorem diameter (hb : ∀ q∈A,q<2^b)
    (hnp : ∀ d<2^b, d≠0 → ∃ w∈A, w^^^d∉A) : FourConnected A b := by
  intro x hx y hy z hz t ht
  exact four_moves hb hnp hx hy hz ht

#print axioms connect
#print axioms four_moves
#print axioms diameter
end XorPaths
