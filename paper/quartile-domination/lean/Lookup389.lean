import Bank389
import Frame389

/-! Exhaustive lookup over the feasible root-neighbourhood shapes. -/
open Finset SimpleGraph
namespace WoW389.Probe
open Pri.Arith

def same (u v : Shape) :=
  decide (u.n = v.n ∧ u.a = v.a ∧ u.r = v.r) &&
  allBelow (fun i => decide (u.rt i = v.rt i)) u.r &&
  allBelow (fun i => decide (u.size i = v.size i)) u.width

def seen (s : Shape) := bank.any (same s)

theorem access {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {E : Frame V} {s : Shape} (he : E.Fit G s) (hk : seen s = true) :
    ∃ t c, E.Fit G t ∧ t.check c = true := by
  obtain ⟨t,ht,heq⟩ := List.any_eq_true.mp hk
  obtain ⟨c,hc⟩ := bank_ok t ht
  rw [same,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at heq
  obtain ⟨⟨⟨hn,ha,hr⟩,h1⟩,h2⟩ := heq
  refine ⟨t,c,⟨hn.symm.trans he.n,ha.symm.trans he.a,hr.symm.trans he.r,?_,?_⟩,hc⟩
  · intro j hj
    rw [← hr] at hj
    exact (of_decide_eq_true (all_ok h1 j hj)).symm.trans (he.rt j hj)
  · intro i hi
    have hw : s.width=t.width := by rw [Shape.width,Shape.width,hr]
    rw [← hw] at hi
    exact (of_decide_eq_true (all_ok h2 i hi)).symm.trans (he.size i hi)

def blank (n a : ℕ) : Shape := ⟨n,a,0,fun _ => 0,fun _ => n-min a 2⟩

def pair (n a e w u v : ℕ) : Shape :=
  let x := 4-e-w-u
  let y := 4-e-w-v
  let z := n-min a 2-2-w-x-y
  ⟨n,a,2,fun j => if j=0 then 2*e else e,
    fun i => if i=0 then z else if i=1 then x else if i=2 then y else w⟩

def trio (n a e w p q x y z h : ℕ) : Shape :=
  let b := w-p*q-z
  let l := 4-e-p-b-x-z
  let r := 4-e-q-b-y-z
  let t := 3-p-q-h-x-y-z
  let o := n-min a 2-3-b-l-r-t-x-y-z
  ⟨n,a,3,
    fun j => if j=0 then 2*e+4*p else if j=1 then e+4*q else p+2*q,
    fun i => if i=0 then o else if i=1 then l else if i=2 then r else if i=3 then b
             else if i=4 then t else if i=5 then x else if i=6 then y else z⟩

def extend (n a e w : ℕ) : Bool :=
  decide (n=16+4*a ∧ ((2≤a ∧ e=1 ∧ w=0) ∨ (3≤a ∧ e=1 ∧ w=3) ∨ (a=4 ∧ e=0 ∧ w=3)))

def checkTriple (n a e w p q x y z h : ℕ) :=
  if p+q+h+x+y+z≤3 ∧ p*q+z≤w ∧ e+p+(w-p*q-z)+x+z≤4 ∧ e+q+(w-p*q-z)+y+z≤4
    then seen (trio n a e w p q x y z h) else true

def checkPair (n a e w u v : ℕ) :=
  if u=0 ∧ v=0 ∧ extend n a e w = true then
    allBelow (fun p => allBelow (fun q => allBelow (fun x => allBelow (fun y =>
      allBelow (fun z => allBelow (checkTriple n a e w p q x y z) 3) 4) 4) 4) 2) 2
  else if u ≤ min a 2 ∧ v ≤ min a 2 ∧ e+w+u ≤ 4 ∧ e+w+v ≤ 4
    then seen (pair n a e w u v) else true

def checkLevel (n a : ℕ) :=
  if 1 ≤ a ∧ 16+3*a ≤ n ∧ n ≤ 16+4*a then
    if n≤14+4*a then seen (blank n a)
    else allBelow (fun e => allBelow (fun w => allBelow (fun u =>
      allBelow (checkPair n a e w u) 3) 3) 5) 2
  else true

set_option maxHeartbeats 500000000
set_option maxRecDepth 8000

theorem levelCheck : allBelow (fun n => allBelow (checkLevel n) 5) 33 = true := by
  decide +kernel

theorem levels {n a : ℕ} (ha : 1 ≤ a) (ha' : a ≤ 4)
    (hu : n ≤ 16+4*a) : checkLevel n a = true :=
  all_ok (all_ok levelCheck n (by omega)) a (by omega)

#print axioms access
#print axioms levels
end WoW389.Probe
