import Mathlib.Combinatorics.SimpleGraph.Hall
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Tauto
-- Self-contained extraction of the verified local raw matching argument.
namespace ClackyTLIR
open SimpleGraph Finset
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]
set_option maxHeartbeats 4000000

-- OnceSubdividedList.lean
def dg (G : SimpleGraph V) (v : V) : Nat := by
  classical
  exact ((Finset.univ : Finset V).filter (G.Adj v)).card

omit [DecidableEq V] in
theorem dg_eq (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    dg G v = G.degree v := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree G v]
  unfold dg
  congr 1
  ext u
  simp [SimpleGraph.mem_neighborFinset]

def TwoTotal (G : SimpleGraph V) : Prop :=
  ∃ R : SimpleGraph V, ∃ bit : V → Nat, R ≤ G ∧
    (∀ v, bit v ≤ 1) ∧
    (∀ x y, R.Adj x y → dg R x + bit x ≠ dg R y + bit y) ∧
    (∀ x y, G.Adj x y → ¬ R.Adj x y →
      dg G x - dg R x + (1-bit x) ≠ dg G y - dg R y + (1-bit y))

-- OnceSubdividedDegenerate.lean
theorem dg_sdiff (G R : SimpleGraph V) (hR : R ≤ G) (v : V) :
    dg (G \ R) v = dg G v - dg R v := by
  classical
  rw [dg_eq, dg_eq G, dg_eq R]
  rw [←SimpleGraph.card_neighborFinset_eq_degree (G \ R) v,
    ←SimpleGraph.card_neighborFinset_eq_degree G v, ←SimpleGraph.card_neighborFinset_eq_degree R v]
  have hsub : R.neighborFinset v ⊆ G.neighborFinset v := by
    intro u hu
    simp only [SimpleGraph.mem_neighborFinset] at *
    exact hR hu
  have he : (G \ R).neighborFinset v = G.neighborFinset v \ R.neighborFinset v := by
    ext u
    simp [SimpleGraph.mem_neighborFinset]
  rw [he,Finset.card_sdiff_of_subset hsub]

namespace DengQiu
-- DengQiuSaturation.lean
omit [DecidableEq V] in
lemma dg_mono {R S : SimpleGraph V} (h : R ≤ S) (v : V) : dg R v ≤ dg S v := by
  classical
  rw [dg_eq,dg_eq]
  exact SimpleGraph.degree_le_of_le h

end DengQiu

-- ParityTwoTotal.lean
/-- A binary vertex bit forces the parity of any nonnegative edge degree. -/
def scoreParityBit (a p : ℕ) : ℕ := (a+p)%2

theorem scoreParityBit_le (a p : ℕ) : scoreParityBit a p≤1 := by
  unfold scoreParityBit
  omega

theorem scoreParityBit_correct (a p : ℕ) (hp : p≤1) :
    (a+scoreParityBit a p)%2=p := by
  unfold scoreParityBit
  omega

/-- Desired parity of the other color is forced by the full degree and
the first color's parity. -/
def blueParity (G : SimpleGraph V) (p : V→ℕ) (v : V) : ℕ :=
    (dg G v+1+p v)%2

omit [DecidableEq V] in
theorem blueParity_le (G : SimpleGraph V) (p : V→ℕ) (v : V) :
    blueParity G p v≤1 := by unfold blueParity; omega

omit [DecidableEq V] in
theorem blueParity_eq_degreeParity (G : SimpleGraph V) (p : V→ℕ)
    (x y : V) (hp : p x=p y) (hq : blueParity G p x=blueParity G p y) :
    dg G x%2=dg G y%2 := by
  unfold blueParity at hq
  omega

omit [DecidableEq V] in
theorem blueParity_ne_cross (G : SimpleGraph V) (p : V→ℕ)
    (hp : ∀ v,p v≤1) (x y : V) (hpn : p x≠p y)
    (hd : dg G x%2=dg G y%2) :
    blueParity G p x≠blueParity G p y := by
  have hx:=hp x
  have hy:=hp y
  unfold blueParity
  omega

-- ParityTwoTotal.lean
def parityBlueBase (G : SimpleGraph V) (p : V→ℕ) : SimpleGraph V where
  Adj x y:=G.Adj x y ∧ p x=p y
  symm:=⟨fun _ _ h=>⟨h.1.symm,h.2.symm⟩⟩
  loopless:=⟨fun v h=>G.loopless.irrefl v h.1⟩

-- ParityResidualRepair.lean
def parityBad (G : SimpleGraph V) (p : V→ℕ) : SimpleGraph V where
  Adj x y:=G.Adj x y ∧ p x=p y ∧ dg G x%2=dg G y%2
  symm:=⟨fun _ _ h=>⟨h.1.symm,h.2.1.symm,h.2.2.symm⟩⟩
  loopless:=⟨fun v h=>G.loopless.irrefl v h.1⟩

-- ParityMatchingRepair.lean
omit [DecidableEq V] in
theorem parityTwoTotalWithResidual (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : V→ℕ) (hp : ∀ v,p v≤1) (B : SimpleGraph V) (hBG : B≤G)
    (hblue : ∀ v w,B.Adj v w→blueParity G p v=blueParity G p w→
      dg B v+scoreParityBit (dg B v) (blueParity G p v)≠
        dg B w+scoreParityBit (dg B w) (blueParity G p w))
    (hred : ∀ v w,G.Adj v w→¬B.Adj v w→p v=p w→
      dg G v-dg B v+(1-scoreParityBit (dg B v) (blueParity G p v))≠
        dg G w-dg B w+(1-scoreParityBit (dg B w) (blueParity G p w))) :
    TwoTotal G := by
  classical
  let bit (v : V):=scoreParityBit (dg B v) (blueParity G p v)
  have hb (v : V):bit v≤1:=scoreParityBit_le _ _
  have hpar (v : V):(dg B v+bit v)%2=blueParity G p v:=
    scoreParityBit_correct _ _ (blueParity_le G p v)
  have hparR (v : V):(dg G v-dg B v+(1-bit v))%2=p v := by
    have hd:=DengQiu.dg_mono hBG v
    have hh:=hpar v
    have hbit:=hb v
    have hv:=hp v
    unfold blueParity at hh
    omega
  refine ⟨B,bit,hBG,hb,?_,?_⟩
  · intro v w ha he
    have hq:blueParity G p v=blueParity G p w:=
      (hpar v).symm.trans ((congrArg (fun z : ℕ=>z%2) he).trans (hpar w))
    exact hblue v w ha hq he
  · intro v w ha hn he
    have hq:p v=p w:=(hparR v).symm.trans ((congrArg (fun z : ℕ=>z%2) he).trans (hparR w))
    exact hred v w ha hn hq he

-- ParityTwoPhaseRepair.lean
def ParityOptionalGraph (G : SimpleGraph V) (p : V→ℕ) (O : SimpleGraph V) : Prop :=
    ∀ v w,O.Adj v w→G.Adj v w ∧ p v≠p w ∧ dg G v%2=dg G w%2

-- ParityRawMatching.lean
/-- If both possible colors of a residual pair fail, the raw degree
difference is forced. Here x,y are blue degrees while the pair edge
is blue, and both full degrees have the same parity. -/
theorem rawPairObstruction (d e x y q : ℕ) (hx : 1≤x) (hy : 1≤y)
    (hxd : x≤d) (hye : y≤e) (hp : d%2=e%2)
    (hb : x+scoreParityBit x q=y+scoreParityBit y q)
    (hr : d-(x-1)+(1-scoreParityBit (x-1) q)=
          e-(y-1)+(1-scoreParityBit (y-1) q)) :
    (d=e∧x=y)∨(d=e+2∧x=y+1)∨(e=d+2∧y=x+1) := by
  unfold scoreParityBit at *
  omega

/-- Raw degree differences sufficient to avoid the two-color obstruction
on a residual pair. -/
def RawPairSafe (d e x y : ℕ) : Prop :=
  (d=e→x≠y) ∧ (d=e+2→x≠y+1) ∧ (e=d+2→y≠x+1)

theorem rawPairSafeParity (d e x y : ℕ)
    (h : if d=e then x%2≠y%2 else x%2=y%2) : RawPairSafe d e x y := by
  unfold RawPairSafe
  by_cases he:d=e
  · rw [ite_eq_left he] at h
    omega
  · rw [ite_eq_right he] at h
    omega

/-- Optional edges can be selected globally, with no clean-receiver
condition. For a residual matching, assume the initial raw blue degrees
after all optional additions avoid the exact pair obstruction. Recolor
precisely the blue-conflicting bad edges red. Actual total scores in
both colors are then proper. -/
theorem parityRawMatchingTwoTotal (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : V→ℕ) (hp : ∀ v,p v≤1)
    (hmatch : ∀ v,dg (parityBad G p) v≤1)
    (T : SimpleGraph V) (ht : ParityOptionalGraph G p T)
    (hsafe : ∀ v w,(parityBad G p).Adj v w→
      RawPairSafe (dg G v) (dg G w)
        (dg (parityBlueBase G p⊔T) v) (dg (parityBlueBase G p⊔T) w)) :
    TwoTotal G := by
  classical
  let K:=parityBad G p
  let B0:=parityBlueBase G p
  let A:=B0⊔T
  let q:=blueParity G p
  let F0 (v : V):=dg A v+scoreParityBit (dg A v) (q v)
  have hAG : A≤G:=sup_le (fun _ _ h=>h.1) (fun v w h=>(ht v w h).1)
  let Rm : SimpleGraph V :=
    { Adj:=fun v w=>K.Adj v w∧F0 v=F0 w
      symm:=⟨fun _ _ h=>⟨h.1.symm,h.2.symm⟩⟩
      loopless:=⟨fun v h=>K.loopless.irrefl v h.1⟩ }
  have hRm : Rm≤A:=fun _ _ h=>Or.inl ⟨h.1.1,h.1.2.1⟩
  let B:=A\Rm
  have hBG : B≤G:=fun _ _ h=>hAG h.1
  have hunique (v w z : V) (h1:K.Adj v w) (h2:K.Adj v z):w=z := by
    have hh:=hmatch v
    change dg K v≤1 at hh
    rw [dg_eq,←card_neighborFinset_eq_degree] at hh
    exact card_le_one.mp hh w ((K.mem_neighborFinset v w).mpr h1) z ((K.mem_neighborFinset v z).mpr h2)
  have hRmDeg (v w : V) (h : K.Adj v w):
      dg Rm v=(if F0 v=F0 w then 1 else 0) := by
    by_cases hh:F0 v=F0 w
    · have he:Rm.neighborFinset v={w} := by
        ext z
        rw [mem_neighborFinset,mem_singleton]
        exact ⟨fun hz=>hunique v z w hz.1 h,fun he=>he.symm ▸ (show Rm.Adj v w from ⟨h,hh⟩)⟩
      rw [dg_eq,←card_neighborFinset_eq_degree,he,card_singleton,ite_eq_left hh]
    · have he:Rm.neighborFinset v=∅ := by
        ext z
        simp only [mem_neighborFinset,notMem_empty,iff_false]
        intro hz
        exact hh ((hunique v z w hz.1 h) ▸ hz.2)
      rw [dg_eq,←card_neighborFinset_eq_degree,he,card_empty,ite_eq_right hh]
  have hBDeg (v w : V) (h : K.Adj v w):
      dg B v=dg A v-(if F0 v=F0 w then 1 else 0) := by
    rw [show B=A\Rm from rfl,dg_sdiff A Rm hRm,hRmDeg v w h]
  have hApos (v w : V) (h : K.Adj v w):1≤dg A v := by
    rw [dg_eq,←card_neighborFinset_eq_degree]
    exact card_pos.mpr ⟨w,(A.mem_neighborFinset v w).mpr (Or.inl ⟨h.1,h.2.1⟩)⟩
  apply parityTwoTotalWithResidual G p hp B hBG
  · intro v w h hq
    have hK : K.Adj v w := by
      rcases h.1 with hA|hT
      · exact ⟨hA.1,hA.2,blueParity_eq_degreeParity G p v w hA.2 hq⟩
      · have hh:=ht v w hT
        exact False.elim (blueParity_ne_cross G p hp v w hh.2.1 hh.2.2 hq)
    have hn : F0 v≠F0 w := fun he=>h.2 ⟨hK,he⟩
    have hdv:=hBDeg v w hK
    have hdw:=hBDeg w v hK.symm
    rw [ite_eq_right hn,Nat.sub_zero] at hdv
    rw [ite_eq_right (Ne.symm hn),Nat.sub_zero] at hdw
    change dg B v+scoreParityBit (dg B v) (q v)≠dg B w+scoreParityBit (dg B w) (q w)
    rw [hdv,hdw]
    exact hn
  · intro v w h hn he hRed
    have hrm : Rm.Adj v w := by
      by_contra hh
      exact hn ⟨Or.inl ⟨h,he⟩,hh⟩
    have hK:=hrm.1
    have hf:=hrm.2
    have hdv:=hBDeg v w hK
    have hdw:=hBDeg w v hK.symm
    rw [ite_eq_left hf] at hdv
    rw [ite_eq_left hf.symm] at hdw
    have hq : q v=q w := by
      dsimp [q,blueParity]
      have hp':=hK.2.2
      omega
    change dg G v-dg B v+(1-scoreParityBit (dg B v) (q v))=
      dg G w-dg B w+(1-scoreParityBit (dg B w) (q w)) at hRed
    rw [hdv,hdw,←hq] at hRed
    have hBlue:dg A v+scoreParityBit (dg A v) (q v)=dg A w+scoreParityBit (dg A w) (q v) := by
      simpa only [F0,←hq] using hf
    have hob:=rawPairObstruction (dg G v) (dg G w) (dg A v) (dg A w) (q v)
      (hApos v w hK) (hApos w v hK.symm) (DengQiu.dg_mono hAG v) (DengQiu.dg_mono hAG w)
      hK.2.2 hBlue hRed
    have hs:=hsafe v w hK
    rcases hob with h|h|h
    · exact hs.1 h.1 h.2
    · exact hs.2.1 h.1 h.2
    · exact hs.2.2 h.1 h.2

#print axioms rawPairObstruction
#print axioms parityRawMatchingTwoTotal

end
end ClackyTLIR
