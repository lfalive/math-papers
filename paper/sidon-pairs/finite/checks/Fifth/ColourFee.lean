import ColourRules

namespace FiveColours

/-- The fee computed with sums of indicator functions in place of materialized lists. -/
def hit (i j d a b : ℕ) :=
  (a%5 == (d*i+b)%5 || a%5 == (d*j+b)%5).toNat

def tot : List ℕ → (ℕ → ℕ) → ℕ
  | [], _ => 0
  | r::T, f => f r + tot T f

def t3 (i j a b c : ℕ) :=
  hit i j 1 (a+b) c + (hit i j 1 (a+c) b + hit i j 1 (b+c) a)
def t2 (i j n a b : ℕ) :=
  hit i j 1 (a+a) b + (hit i j 1 (b+b) a +
    (hit i j 2 (a+b) 0 + hit i j 2 (n+a) b))

def triangular (i j a : ℕ) : List ℕ → ℕ
  | [] => 0
  | b::U => tot U (t3 i j a b) + triangular i j a U

def previous (i j n : ℕ) (F : List ℕ) : List ℕ → ℕ
  | [] => 0
  | a::U =>
    hit i j 1 a 0 + (hit i j 3 (n+a) 0 +
      (tot F (fun t ↦ hit i j 1 t a) + tot U (t2 i j n a) +
       triangular i j a U + previous i j n F U))

def cost (i j n : ℕ) (F U : List ℕ) :=
  tot F (fun t ↦ hit i j 2 t 0) + previous i j n F U

def countRules (i j : ℕ) (L : List Linear) :=
  (L.filter (Linear.test i j)).length

lemma tally_one (i j d a b : ℕ) (hp : 0 < d) (L : List Linear) :
    countRules i j (⟨d,a,b,hp⟩ :: L) = hit i j d a b + countRules i j L := by
  change countRules i j (⟨d,a,b,hp⟩ :: L) =
    (Linear.test i j ⟨d,a,b,hp⟩).toNat + countRules i j L
  rw [countRules,List.filter_cons]
  by_cases hc : Linear.test i j ⟨d,a,b,hp⟩ = true
  · rw [ite_eq_left hc,hc,List.length_cons,Nat.add_comm]
    rfl
  rw [ite_eq_right hc,Bool.eq_false_iff.mpr hc]
  simp [countRules]

lemma tally_add (i j : ℕ) (A B : List Linear) :
    countRules i j (A++B) = countRules i j A + countRules i j B := by
  simp [countRules]

lemma tally_three (i j a b : ℕ) (U : List ℕ) :
    countRules i j (U.flatMap (three a b)) = tot U (t3 i j a b) := by
  induction U with
  | nil => rfl
  | cons c U ih =>
    rw [List.flatMap_cons,tally_add,ih,tot,three]
    simp only [tally_one,t3,show countRules i j [] = 0 from rfl,Nat.add_zero]

lemma tally_two (i j n a : ℕ) (U : List ℕ) :
    countRules i j (U.flatMap (two n a)) = tot U (t2 i j n a) := by
  induction U with
  | nil => rfl
  | cons b U ih =>
    rw [List.flatMap_cons,tally_add,ih,tot,two]
    simp only [tally_one,t2,show countRules i j [] = 0 from rfl,Nat.add_zero]

lemma tally_triples (i j a : ℕ) (U : List ℕ) :
    countRules i j (triples a U) = triangular i j a U := by
  induction U with
  | nil => rfl
  | cons b U ih => rw [triples,tally_add,tally_three,ih,triangular]

lemma tally_prev (i j n : ℕ) (F U : List ℕ) :
    countRules i j (insertions n F U) = previous i j n F U := by
  induction U with
  | nil => rfl
  | cons a U ih =>
    have hF : countRules i j (F.map (fun t ↦ ⟨1,t,a,by decide⟩)) =
        tot F (fun t ↦ hit i j 1 t a) := by
      clear ih
      induction F with
      | nil => rfl
      | cons t F hf => rw [List.map_cons,tally_one,hf,tot]
    rw [insertions,tally_one,tally_one,tally_add,tally_add,tally_add,hF,
      tally_two,tally_triples,ih,previous]

lemma fee_eq_cost (i j n : ℕ) (F U : List ℕ) : fee i j n F U = cost i j n F U := by
  change countRules i j (rules n F U) = _
  rw [rules,tally_add,tally_prev,cost]
  congr 1
  induction F with
  | nil => rfl
  | cons t F ih => rw [List.map_cons,tally_one,ih,tot]

#print axioms fee_eq_cost
end FiveColours
