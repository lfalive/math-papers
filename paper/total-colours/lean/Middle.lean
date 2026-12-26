import TriangleBits
import Virtual
namespace ClackyTLIR.Split
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V]
set_option maxHeartbeats 2500000

open Stars
variable {G R : SimpleGraph V} {p : V → ℕ} {J : V → Finset V}

def goodScore (G : SimpleGraph V) (p : V → ℕ) (R : SimpleGraph V) (y : V → ℕ) :=
  ok (dg G) (blueParity G p) (fun i => dg (parityBlueBase G p) i + y i - dg R i) R

lemma ring_deg (hc : GoodCut G p) {v a b : V} (hn : a ≠ b)
    (ha : (parityBad G p).Adj v a) (hb : (parityBad G p).Adj v b) :
    dg (parityBad G p) v=2 ∧ dg (parityOptionalHost G p) v=2 ∧
    ∀ i, (parityBad G p).Adj v i → i=a ∨ i=b := by
  let K := parityBad G p
  have hh : 2 ≤ dg K v := by
    by_contra! h;exact hn (sole (by omega : dg K v ≤ 1) ha hb)
  have he : dg K v=2 ∧ dg (parityOptionalHost G p) v=2 := by
    have := hc.four v;have := hc.half v;unfold K at *;omega
  refine ⟨he.1,he.2,?_⟩
  have hj : ({a,b} : Finset V) = K.neighborFinset v := by
    apply eq_of_subset_of_card_le
    · intro i hi
      simp only [mem_insert,mem_singleton] at hi
      rw [mem_neighborFinset]
      exact hi.elim (fun e => e.symm ▸ ha) (fun e => e.symm ▸ hb)
    simp [card_neighborFinset_eq_degree,←dg_eq,he.1,hn]
  intro i hi
  have := (K.mem_neighborFinset _ _).mpr hi
  rw [←hj,mem_insert,mem_singleton] at this
  exact this

def level (G : SimpleGraph V) (p : V → ℕ) (R : SimpleGraph V) (v : V) (t : ℕ) : ℤ :=
  blue (dg (parityBlueBase G p) v + t - dg R v) (blueParity G p v)

def penalty (G R : SimpleGraph V) (v w : V) : ℤ :=
  if R.Adj v w then (dg G v : ℤ) - dg G w else 0

lemma level_jump (hr : R ≤ parityBad G p) (v : V) {t : ℕ} (h : t ≤ 2) :
    Jump (level G p R v 1 - level G p R v t) := by
  have := DengQiu.dg_mono (hr.trans (contains G p)) v
  unfold Jump level blue scoreParityBit
  omega

lemma score_test {x : V → ℕ} (hx : ∀ i, x i ≤ dg (parityOptionalHost G p) i) (v w : V) :
    goodScore G p R x v w ↔
    level G p R v (x v) - level G p R w (x w) - penalty G R v w ≠ 0 := by
  have := count_room G p v
  have := count_room G p w
  have := hx v
  have := hx w
  have := scoreParityBit_le (dg (parityBlueBase G p) v + x v - dg R v) (blueParity G p v)
  have := scoreParityBit_le (dg (parityBlueBase G p) w + x w - dg R w) (blueParity G p w)
  simp only [goodScore,ok,level,penalty,red,blue]
  split <;> omega

def Live (G : SimpleGraph V) (p : V → ℕ) (R : SimpleGraph V) (x : V → ℕ) :=
  (∀ i, x i ≤ dg (parityOptionalHost G p) i) ∧
  ∀ i j, (parityBad G p).Adj i j → goodScore G p R x i j

theorem switch3 (hc : GoodCut G p) (hr : R ≤ parityBad G p) {x : V → ℕ} (hx : Live G p R x)
    {u a b c : V} (h : Ring3 (parityBad G p) (parityOptionalHost G p) u a b c) :
    ∃ y, Live G p R y ∧ (y a=1 ∨ y b=1 ∨ y c=1) ∧
      ∀ i, y i = x i ∨ (dg (parityBad G p) i=2 ∧ y i=1) := by
  obtain ⟨ka,oa,ea⟩ := ring_deg hc h.bc.ne h.ab h.ac
  obtain ⟨kb,ob,eb⟩ := ring_deg hc h.ac.ne h.ab.symm h.bc
  obtain ⟨kc,oc,ec⟩ := ring_deg hc h.ab.ne h.ac.symm h.bc.symm
  let f := level G p R
  let L (v w : V) := f v (x v) - f w (x w) - penalty G R v w
  let D (v : V) := f v 1 - f v (x v)
  have nz (v w) (e : (parityBad G p).Adj v w) : L v w ≠ 0 :=
    (score_test hx.1 _ _).mp (hx.2 v w e)
  have okd (v) (hv : dg (parityOptionalHost G p) v=2) : Jump (D v) :=
    level_jump hr v (hv ▸ hx.1 v)
  obtain ⟨i,j,k,hn,hab,hbc,hca⟩ := triangle_bits _ _ _ _ _ _
    (nz a b h.ab) (nz b c h.bc) (nz c a h.ac.symm) (okd a oa) (okd b ob) (okd c oc)
  let move (v : V) := (v=a ∧ i=true) ∨ (v=b ∧ j=true) ∨ (v=c ∧ k=true)
  let y (v : V) := if move v then 1 else x v
  have hm (v : V) : y v = x v ∨ (dg (parityBad G p) v=2 ∧ y v=1) := by
    by_cases hm : move v
    · right
      refine ⟨?_,ite_eq_left hm⟩
      rcases hm with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;> assumption
    exact Or.inl (ite_eq_right hm)
  have hy (v : V) : y v ≤ dg (parityOptionalHost G p) v := by
    rcases hm v with hh|⟨h1,h2⟩
    · rw [hh];exact hx.1 v
    have := hc.half v;omega
  have ya : y a=if i then 1 else x a := by simp [y,move,h.ab.ne,h.ac.ne]
  have yb : y b=if j then 1 else x b := by simp [y,move,h.ab.ne.symm,h.bc.ne]
  have yc : y c=if k then 1 else x c := by simp [y,move,h.ac.ne.symm,h.bc.ne.symm]
  have go (v w : V) (i j : Bool) (hv : y v=if i then 1 else x v)
      (hw : y w=if j then 1 else x w)
      (e : L v w+(if i then D v else 0)-(if j then D w else 0) ≠ 0) :
      goodScore G p R y v w := by
    apply (score_test hy v w).mpr
    dsimp only [L,D,f] at e
    rw [hv,hw]
    cases i <;> cases j <;> simp only [Bool.false_eq_true,ite_false,ite_true] at e ⊢ <;> omega
  have ab := go a b _ _ ya yb hab
  have bc := go b c _ _ yb yc hbc
  have ca := go c a _ _ yc ya hca
  refine ⟨y,⟨hy,?_⟩,?_,hm⟩
  · intro v w hvw
    by_cases h1 : v=a
    · subst v; rcases ea w hvw with rfl|rfl
      · exact ab
      exact ok_flip ca
    by_cases h2 : v=b
    · subst v; rcases eb w hvw with rfl|rfl
      · exact ok_flip ab
      exact bc
    by_cases h3 : v=c
    · subst v;rcases ec w hvw with rfl|rfl
      · exact ca
      exact ok_flip bc
    have vw : y v=x v := by simp [y,move,h1,h2,h3]
    have ww : y w=x w := by
      have nw : ¬ move w := by
        rintro (⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩)
        · exact (ea v hvw.symm).elim h2 h3
        · exact (eb v hvw.symm).elim h1 h3
        exact (ec v hvw.symm).elim h1 h2
      exact ite_eq_right nw
    rw [score_test hy,vw,ww]
    exact nz _ _ hvw
  rw [ya,yb,yc]
  rcases hn with hn|hn|hn <;> simp [hn]

#print axioms switch3
#print axioms level_jump
end
end ClackyTLIR.Split
