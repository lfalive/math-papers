import Circuit
namespace FixedTotals
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} {D : Mat V}
set_option maxHeartbeats 1700000
namespace Circuit
variable (C : Circuit D)

lemma nxt_lt {i : ℕ} (hi : i < C.m) : nxt C.m i < C.m := by
  unfold nxt
  split <;> omega

lemma prv_lt {i : ℕ} (hi : i < C.m) : prv C.m i < C.m := by
  unfold prv
  split <;> omega

lemma np {i : ℕ} (hi : i < C.m) : nxt C.m (prv C.m i) = i := by
  unfold nxt prv
  split_ifs <;> omega

lemma pn {i : ℕ} (_hi : i < C.m) : prv C.m (nxt C.m i) = i := by
  by_cases h : i+1=C.m
  · simp [nxt,h,prv]
    omega
  · simp [nxt,h,prv]

lemma incoming {i : ℕ} (hi : i < C.m) : single D (C.p (prv C.m i)) (C.p i) := by
  have h := C.edge (C.prv_lt hi)
  rwa [C.np hi] at h

def link (x y : V) := ∃ i < C.m, C.p i = x ∧ C.p (nxt C.m i) = y
def on (x : V) := ∃ i < C.m, C.p i = x ∧ (i%2=0 ↔ D (C.p 0) (C.p 0))
def diag (x : V) := if x=C.p 0 ∧ C.m%2=1 then ¬D x x else D x x
def fixup (x y : V) : Prop :=
  if x=y then C.diag x
  else if C.link x y then C.on x
  else if C.link y x then C.on y else D x y

lemma link_s {x y : V} (h : C.link x y) : single D x y := by
  obtain ⟨i,hi,rfl,rfl⟩ := h
  exact C.edge hi

lemma unequal {x y : V} (h : C.link x y) : x ≠ y := by
  rintro rfl
  exact (C.link_s h).2 (C.link_s h).1

lemma anti {x y : V} (h : C.link x y) : ¬C.link y x :=
  fun k => (C.link_s h).2 (C.link_s k).1

lemma along {x y : V} (h : C.link x y) :
    C.fixup x y = C.on x ∧ C.fixup y x = C.on x := by
  simp only [fixup,ite_eq_right (C.unequal h),ite_eq_right (C.unequal h).symm,ite_eq_left h,ite_eq_right (C.anti h),
    and_self]

lemma link_n {i : ℕ} (hi : i < C.m) : C.link (C.p i) (C.p (nxt C.m i)) :=
  ⟨i,hi,rfl,rfl⟩

lemma link_p {i : ℕ} (hi : i < C.m) : C.link (C.p (prv C.m i)) (C.p i) :=
  ⟨_,C.prv_lt hi,rfl,congrArg _ (C.np hi)⟩

lemma at_on {i : ℕ} (hi : i < C.m) : C.on (C.p i) ↔ (i%2=0 ↔ D (C.p 0) (C.p 0)) := by
  constructor
  · rintro ⟨j,hj,hji,h⟩
    rwa [C.inj hj hi hji] at h
  · exact fun h => ⟨i,hi,rfl,h⟩

lemma balance {i : ℕ} (hi : i < C.m) :
    tick (C.diag (C.p i)) + tick (C.on (C.p i)) + tick (C.on (C.p (prv C.m i))) =
    tick (D (C.p i) (C.p i)) + 1 := by
  rw [propext (C.at_on hi),propext (C.at_on (C.prv_lt hi))]
  by_cases h : i=0
  · subst i
    by_cases hd : D (C.p 0) (C.p 0)
    · simp [diag,tick,hd,prv]
      split_ifs <;> omega
    · simp [diag,tick,hd,prv]
      split_ifs <;> omega
  · have hh : C.p i ≠ C.p 0 := fun e => h (C.inj hi C.pos e)
    by_cases hd : D (C.p 0) (C.p 0)
    · simp [diag,tick,hh,hd,prv,h]
      split_ifs <;> omega
    · simp [diag,tick,hh,hd,prv,h]
      split_ifs <;> omega

#print axioms balance
end Circuit
end
end FixedTotals
