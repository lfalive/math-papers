import XorFour

/-! Periodic differences, the orbits on pairs and the uniform four-move bound. -/
namespace XorMoves
theorem periodic_step (A : Finset ℕ) (b d : ℕ) (hper : ∀ q∈A,q^^^d∈A) {u v : ℕ×ℕ}
    (hu : u.1∈A) (he : u.2=u.1^^^d) (hs : step A b u v) : v.1∈A ∧ v.2=v.1^^^d := by
  obtain ⟨k,_,rfl⟩ := hs
  have hswap : u.2^^^k=(u.1^^^k)^^^d := by rw [he,Nat.xor_assoc,Nat.xor_comm d k,←Nat.xor_assoc]
  have hiffmem : (u.1^^^k∈A) ↔ (u.2^^^k∈A) := by
    rw [hswap]
    constructor
    · exact fun h => hper _ h
    · intro h
      have h' := hper _ h
      rwa [xor_cancel_right] at h'
  by_cases hk : u.1^^^k∈A
  · change f A k u.1∈A ∧ f A k u.2=f A k u.1^^^d
    unfold f
    rw [ite_eq_left hk,ite_eq_left (hiffmem.mp hk)]
    exact ⟨hk,hswap⟩
  · have h2 : u.2^^^k∉A := fun h => hk (hiffmem.mpr h)
    change f A k u.1∈A ∧ f A k u.2=f A k u.1^^^d
    unfold f
    rw [ite_eq_right hk,ite_eq_right h2]
    exact ⟨hu,he⟩
theorem periodic_reach (A : Finset ℕ) (b d : ℕ) (hper : ∀ q∈A,q^^^d∈A) {u v : ℕ×ℕ}
    (hu : u.1∈A) (he : u.2=u.1^^^d) (hr : R A b u v) : v.1∈A ∧ v.2=v.1^^^d := by
  induction hr with
  | refl => exact ⟨hu,he⟩
  | tail _ hs ih => exact periodic_step A b d hper ih.1 ih.2 hs
#print axioms periodic_step
#print axioms periodic_reach
end XorMoves

namespace XorPaths
open XorMoves

variable {A : Finset ℕ} {b : ℕ}

theorem idle (A : Finset ℕ) (b : ℕ) (p : ℕ × ℕ) : step A b p p :=
  ⟨0,by exact Nat.two_pow_pos _,by simp [f]⟩

theorem perm {u : ℕ} (hu : u ∈ A) (k : ℕ) :
    f A k u ∈ A ∧ f A k (f A k u) = u := by
  have good : f A k u ∈ A := by unfold f;split <;> assumption
  refine ⟨good,?_⟩
  by_cases h : u ^^^ k ∈ A
  · simp [f,h,hu]
  simp [f,h]

theorem reverse_path {p q : ℕ × ℕ} (h1 : p.1∈A) (h2 : p.2∈A) (h : R A b p q) :
    q.1∈A ∧ q.2∈A ∧ R A b q p := by
  induction h with
  | refl => exact ⟨h1,h2,.refl⟩
  | tail _ e ih =>
    obtain ⟨k,hk,rfl⟩ := e
    obtain ⟨i,hi⟩ := perm ih.1 k
    obtain ⟨j,hj⟩ := perm ih.2.1 k
    refine ⟨i,j,Relation.ReflTransGen.head ?_ ih.2.2⟩
    exact ⟨k,hk,Prod.ext hi.symm hj.symm⟩

theorem obstruct {x y z t : ℕ} (hx : x∈A) (h : R A b (x,y) (z,t))
    (hn : x^^^y ≠ z^^^t) : ∃ c∈A, c^^^(x^^^y)∉A := by
  by_contra! hp
  have he := (periodic_reach A b (x^^^y) hp hx (xor_cancel x y).symm h).2
  change t=z^^^(x^^^y) at he
  exact hn (by rw [he,xor_cancel])

theorem classify {x y z t : ℕ} (hb : ∀ q∈A, q<2^b)
    (hx : x∈A) (hy : y∈A) (hz : z∈A) (ht : t∈A) :
    R A b (x,y) (z,t) ↔ x^^^y=z^^^t ∨
      ((∃ c∈A, c^^^(x^^^y)∉A) ∧ (∃ w∈A, w^^^(z^^^t)∉A)) := by
  constructor
  · intro h
    by_cases he : x^^^y = z^^^t
    · exact .inl he
    exact .inr ⟨obstruct hx h he,obstruct hz (reverse_path hx hy h).2.2 (Ne.symm he)⟩
  rintro (h|⟨u,v⟩)
  · exact Relation.ReflTransGen.single (align hz ht (hb _ hx) (hb _ hz) h)
  exact four_reach (connect hb hx hy hz ht u v)

theorem optimal {x y z t : ℕ} (hb : ∀ q∈A, q<2^b)
    (hx : x∈A) (hy : y∈A) (hz : z∈A) (ht : t∈A) :
    R A b (x,y) (z,t) ↔ four A b (x,y) (z,t) := by
  refine ⟨fun h => ?_,four_reach⟩
  rcases (classify hb hx hy hz ht).mp h with h|⟨u,v⟩
  · exact ⟨_,⟨_,idle _ _ _,align hz ht (hb _ hx) (hb _ hz) h⟩,
      ⟨_,idle _ _ _,idle _ _ _⟩⟩
  exact connect hb hx hy hz ht u v

#print axioms idle
#print axioms reverse_path
#print axioms classify
#print axioms optimal
end XorPaths
