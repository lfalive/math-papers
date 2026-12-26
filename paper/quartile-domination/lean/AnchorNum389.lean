import AnchorWeights389

/-! Integer prices for one seed and one row of a perfect-matching experiment. -/
open Finset
namespace WoW389.Anchor
noncomputable section
open Pri Pri.Arith

def tau (k : ℕ) : ℕ := if k≤1 then 0 else if k=2 then 1130825828 else if k=3 then 1203646269 else 1203646269
def rebate (k : ℕ) : ℕ := if k≤1 then 0 else if k=2 then 518439920 else if k=3 then 191901953 else 74068456
def b0 (k : ℕ) := digit 10 1074851100089613560019569718004509826501112372600306344228113110771500000000000000000000 (min k 8)
def c00 (k : ℕ) := digit 10 11148100002786947000750230900222125920076524757000000000000000000000000000000 (min k 8)
def c02 (k : ℕ) := digit 10 16427130003314369000691435100153595430039844107007956232400000000000000000000 (min k 8)
def c03 (k : ℕ) := digit 10 452560000203066000075840600026292120009042712000000000000000000000000000000 (min k 8)
def b1 (k : ℕ) := digit 10 7538216500756592760077531416008339025800941797450260287480079156887700000000000000000000 (min k 8)
def c10 (k : ℕ) := digit 10 2267050000575651000186090100049954490022737271011059729300000000000000000000 (min k 8)
def c12 (k : ℕ) := digit 10 93750000001136506000070568000107805240020961625006081379100000000000000000000 (min k 8)
def c13 (k : ℕ) := digit 10 93750000000000000000000000000006454750000000000002103262900000000000000000000 (min k 8)

def tag (k : ℕ) := min k 4 - 1
def b (i k : ℕ) := if i=0 then b0 k else b1 k
def neg (i k : ℕ) := if i=0 then c00 k else c10 k
def inc (i k h : ℕ) :=
  if h=2 then if i=0 then c02 k else c12 k
  else if h=3 then if i=0 then c03 k else c13 k
  else 0
def chi (i k h : ℕ) : ℤ :=
  if i=0 ∧ k=1 then (tau h:ℤ)-tau 4
  else if h≤1 then -(neg i k:ℤ) else inc i k h
def discount (k r : ℕ) := if r=1 then rebate k else 0
def label (k r : ℕ) := if r=1 then 0 else tag k
def earn (k r : ℕ) := goal (tag k) - discount k r

def expense (i k : ℕ) : ℕ :=
  if k=0 then S
  else if k=1 then (if i=0 then anchor+2*tau 4 else S)
  else if i=0 then b0 k else S+b1 k-goal (tag k)

def slot (i k s l : ℕ) := max (debit 0 s l) (max (debit 1 s l - inc i k 2)
  (max (debit 2 s l - inc i k 3) (debit 3 s l)))

def witnessRow (i k B r p L : ℕ) :=
  let g := B+r
  let w := 2*i+r
  let s := w+3*p+2*g*L
  let u := if g=0 then L else 0
  discount k r+B*neg i k +
    (if 2 ≤ g then 0 else
      (if i=1 then debit (label k r) (s-w) u else 0) +
      p*debit 0 (s-3) u +
      (if u=1 then 0 else L*slot i k (s-2*g) (u-1)))

def rowTest (i k B r a p : ℕ) : Bool :=
  let K := k+1-i
  let L := K-B-a-2*p
  decide (r ≤ i → a ≤ r → B+a+2*p ≤ K → witnessRow i k B r p L ≤ b i k)

def profileTest (i k : ℕ) :=
  allBelow (fun B => allBelow (fun r => allBelow (fun a =>
     allBelow (rowTest i k B r a) 5) 2) 2) 10

set_option maxHeartbeats 6000000
set_option maxRecDepth 4000

theorem all_rows : allBelow (fun i => allBelow (fun j => profileTest i (j+2)) 7) 2 = true :=
  by decide +kernel

theorem profile_ok {i k B r a p L : ℕ}
    (hi : i ≤ 1) (hk : 2 ≤ k ∧ k ≤ 8) (hr : r ≤ i)
    (ha : a ≤ r) (he : B+a+2*p+L = k+1-i) :
    witnessRow i k B r p L ≤ b i k := by
  have h1 := all_ok (all_ok all_rows i (by omega)) (k-2) (by omega)
  rw [Nat.sub_add_cancel hk.1,profileTest] at h1
  have h2 := all_ok (all_ok (all_ok (all_ok h1 B (by omega)) r (by omega)) a (by omega))
    p (by omega)
  unfold rowTest at h2
  have h3 := of_decide_eq_true h2 hr ha (by omega)
  rwa [show k+1-i-B-a-2*p=L by omega] at h3

#print axioms profile_ok
end
end WoW389.Anchor
