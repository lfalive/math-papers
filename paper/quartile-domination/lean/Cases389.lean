import BinRaw389
import Sample389

/-! Finite sampling profiles for multiplicity two. -/
open Finset SimpleGraph
namespace WoW389.Probe
open Pri.Arith

abbrev Vec := ℕ → ℕ
def bit (i j : ℕ) := i / 2^j % 2
def pop (r i : ℕ) := acc (bit i) r
def touch (r i t : ℕ) := acc (fun j => bit i j*bit t j) r

structure Shape where
  n : ℕ
  a : ℕ
  r : ℕ
  rt : Vec
  size : Vec

structure Plan where
  weight : ℕ
  mask : ℕ
  quota : Vec

structure Book where
  rate : Vec
  fee : Vec
  plans : List Plan

def lsum {α : Type} (f : α → ℕ) : List α → ℕ
  | [] => 0
  | x::xs => f x + lsum f xs
def mults (f : Vec) : ℕ → ℕ
  | 0 => 1
  | k+1 => mults f k * f k

namespace Shape
variable (s : Shape)

def width := 2^s.r
def forced := min s.a 2
def need := 8 + 2*s.a
def rootD (j : ℕ) := if j=2 then 3 else 4
def cap (d : ℕ) := if d≤1 then 0 else if d=2 then s.a-s.forced
   else if d=3 then 2-(s.r-2) else if d=4 then 2-min s.r 2 else 2
def limit (i j : ℕ) := s.size j - if i=j then 1 else 0
def weight (p : Plan) := p.weight*mults (fun j => Lottery.choose (s.size j) (p.quota j)) s.width
def amount (p : Plan) := s.forced + pop s.r p.mask + acc p.quota s.width

def valid (p : Plan) :=
  allBelow (fun j => decide (p.quota j ≤ s.size j)) s.width &&
  allBelow (fun j => decide (bit p.mask j = 1 ∨
    pop s.r (s.rt j) + acc (fun i => s.size i * bit i j) s.width + 2 ≤
    rootD j + touch s.r (s.rt j) p.mask + acc (fun i => p.quota i * bit i j) s.width)) s.r

def budget (c : Book) :=
  lsum (fun p => s.weight p * s.amount p) c.plans +
    acc (fun d => s.cap d * c.rate d) s.n +
    acc (fun i => s.size i * c.fee i) s.width

def money (c : Book) := c.plans.all s.valid &&
  decide (s.budget c < lsum s.weight c.plans * s.need)

abbrev Duo := ℕ × ℕ
def two (l u h : ℕ) : Duo :=
  (Lottery.choose (l-u) h, if h=0 then 0 else u * Lottery.choose (l-u) (h-1))
def con (a b : Duo) : Duo := (a.1*b.1, a.2*b.1+a.1*b.2)
def cells (p : Plan) (i : ℕ) (v : Vec) : ℕ → Duo
  | 0 => (1,0)
  | k+1 => con (cells p i v k) (two (s.limit i (k+1)) (v (k+1)) (p.quota (k+1)))

def tailCell (i : ℕ) (v : Vec) (p : Plan) : Duo :=
  let z := s.cells p i v (s.width-1)
  let h := touch s.r i p.mask
  if h=0 then (p.weight*z.1,p.weight*z.2)
  else if h=1 then (0,p.weight*z.1)
  else (0,0)

def line (i : ℕ) (v : Vec) (u : ℕ) (p : Plan) :=
  con (s.tailCell i v p) (two (s.limit i 0) u (p.quota 0))

def collect (f : Plan → Duo) : List Plan → Duo
  | [] => (0,0)
  | p::ps => let a := f p; let b := collect f ps; (a.1+b.1,a.2+b.2)

def tally (c : Book) (i : ℕ) (v : Vec) (u : ℕ) := collect (s.line i v u) c.plans
def offset (i : ℕ) (v : Vec) := pop s.r i + acc (fun j => v (j+1)) (s.width-1)
def row (c : Book) (i : ℕ) (v : Vec) (u : ℕ) :=
  let d := s.offset i v + u
  let e := s.tally c i v u
  decide (e.1+e.2 ≤ c.rate d + c.fee i ∧ e.1 ≤ c.rate (d+1) + c.fee i)

def walk (lim : Vec) (f : Vec → Bool) : ℕ → Bool
  | 0 => f (fun _ => 0)
  | k+1 => walk lim (fun v => allBelow
    (fun u => f (fun j => if j=k+1 then u else v j)) (lim (k+1)+1)) k

def groupTest (c : Book) (i : ℕ) :=
  if s.size i = 0 then true else
    walk (s.limit i) (fun v => allBelow (s.row c i v) (s.limit i 0 + 1)) (s.width-1)

def check (c : Book) := s.money c && allBelow (s.groupTest c) s.width

end Shape
end WoW389.Probe
