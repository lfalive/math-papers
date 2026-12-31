import Mathlib.Data.Finset.Card
import Mathlib.Data.List.FinRange
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- Each linear equation d X + b = a eliminates at most one representation
   of a fixed target, even when X can be either endpoint. -/
namespace FiveColours

structure Linear where
  d : ℕ
  a : ℕ
  b : ℕ
  pos : 0 < d

namespace Linear

def solve (e : Linear) (x : ℕ) : Prop := e.d*x + e.b = e.a

def test (i j : ℕ) (e : Linear) : Bool :=
  e.a%5 == (e.d*i+e.b)%5 || e.a%5 == (e.d*j+e.b)%5

def representative (n : ℕ) (e : Linear) : ℕ :=
  let x := (e.a-e.b)/e.d
  min x (n-x)

lemma value {e : Linear} {x : ℕ} (h : e.solve x) :
    (e.a-e.b)/e.d = x := by
  unfold solve at h
  rw [← h,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ e.pos]

lemma passes {e : Linear} {x i j : ℕ} (h : e.solve x)
    (hc : x%5=i ∨ x%5=j) : e.test i j := by
  unfold test
  rw [Bool.or_eq_true,beq_iff_eq,beq_iff_eq]
  have he : e.a%5 = (e.d*(x%5)+e.b)%5 := by
    rw [← show e.d*x+e.b=e.a from h,Nat.add_mod,Nat.mul_mod,Nat.add_mod (e.d*(x%5)),
      Nat.mul_mod e.d (x%5),Nat.mod_mod]
  rcases hc with rfl|rfl
  · exact Or.inl he
  · exact Or.inr he

def reduce (e : Linear) : Linear := ⟨e.d,e.a%5,e.b%5,e.pos⟩

lemma test_reduce (i j : ℕ) (e : Linear) : test i j (reduce e) = test i j e := by
  simp only [test,reduce,Nat.mod_mod]
  rw [Nat.add_mod (e.d*i) (e.b%5),Nat.add_mod (e.d*j) (e.b%5),Nat.mod_mod,
    ← Nat.add_mod,← Nat.add_mod]

end Linear

/-- Three distinct old endpoints. -/
def three (a b c : ℕ) : List Linear :=
  [⟨1,a+b,c,by decide⟩,⟨1,a+c,b,by decide⟩,⟨1,b+c,a,by decide⟩]

/-- A repeated old endpoint, a midpoint, or half an old difference. -/
def two (n a b : ℕ) : List Linear :=
  [⟨1,a+a,b,by decide⟩,⟨1,b+b,a,by decide⟩,
   ⟨2,a+b,0,by decide⟩,⟨2,n+a,b,by decide⟩]

def triples (a : ℕ) : List ℕ → List Linear
  | [] => []
  | b::U => U.flatMap (three a b) ++ triples a U

def insertions (n : ℕ) (F : List ℕ) : List ℕ → List Linear
  | [] => []
  | a::U =>
    ⟨1,a,0,by decide⟩ :: ⟨3,n+a,0,by decide⟩ ::
      (F.map (fun t ↦ ⟨1,t,a,by decide⟩) ++ U.flatMap (two n a) ++
        triples a U ++ insertions n F U)

def rules (n : ℕ) (F U : List ℕ) : List Linear :=
  F.map (fun t ↦ ⟨2,t,0,by decide⟩) ++ insertions n F U

def fee (i j n : ℕ) (F U : List ℕ) : ℕ :=
  ((rules n F U).filter (Linear.test i j)).length

def colors (U : List ℕ) : List ℕ := U.map (· % 5)

lemma three_mod (a b c : ℕ) : (three a b c).map Linear.reduce =
    (three (a%5) (b%5) (c%5)).map Linear.reduce := by
  simp [three,Linear.reduce,Nat.add_mod]

lemma two_mod (n a b : ℕ) : (two n a b).map Linear.reduce =
    (two (n%5) (a%5) (b%5)).map Linear.reduce := by
  simp [two,Linear.reduce,Nat.add_mod]

lemma triples_mod (a : ℕ) (U : List ℕ) : (triples a U).map Linear.reduce =
    (triples (a%5) (colors U)).map Linear.reduce := by
  induction U with
  | nil => rfl
  | cons b U ih =>
    rw [triples,show colors (b::U)=b%5 :: colors U from rfl,triples,
        List.map_append,List.map_append,ih]
    congr 1
    simp only [colors,List.map_flatMap,List.flatMap_map]
    exact congrArg (fun h ↦ U.flatMap h) (funext (three_mod a b))

lemma insertions_mod (n : ℕ) (F U : List ℕ) : (insertions n F U).map Linear.reduce =
    (insertions (n%5) (colors F) (colors U)).map Linear.reduce := by
  induction U with
  | nil => rfl
  | cons a U ih =>
    have ht : (U.flatMap (two n a)).map Linear.reduce =
        ((colors U).flatMap (two (n%5) (a%5))).map Linear.reduce := by
      simp only [colors,List.map_flatMap,List.flatMap_map]
      exact congrArg (fun h ↦ U.flatMap h) (funext (two_mod n a))
    rw [insertions,show colors (a::U)=a%5 :: colors U from rfl,insertions]
    simp only [List.map_cons,List.map_append,ih,ht,triples_mod a U]
    simp only [colors,List.map_map,Function.comp_def,Linear.reduce,Nat.mod_mod]
    simp [Nat.add_mod]

lemma fee_mod (i j n : ℕ) (F U : List ℕ) :
    fee i j n F U = fee i j (n%5) (colors F) (colors U) := by
  have he : (rules n F U).map Linear.reduce =
      (rules (n%5) (colors F) (colors U)).map Linear.reduce := by
    rw [rules,rules,List.map_append,List.map_append,insertions_mod]
    simp only [colors,List.map_map,Function.comp_def,Linear.reduce,Nat.mod_mod]
  have hh (l : List Linear) :
      ((l.map Linear.reduce).filter (Linear.test i j)).length =
        (l.filter (Linear.test i j)).length := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      simp only [List.map_cons,List.filter_cons,Linear.test_reduce]
      split <;> simp [ih]
  exact (hh _).symm.trans ((congrArg
    (fun l ↦ (l.filter (Linear.test i j)).length) he).trans (hh _))

#print axioms Linear.value
#print axioms Linear.passes
#print axioms fee_mod

end FiveColours
