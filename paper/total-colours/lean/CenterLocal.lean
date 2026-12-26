import FourCut
namespace ClackyTLIR.Stars
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*}

def blue (a q : ℕ) := a + scoreParityBit a q
def red (d a q : ℕ) := d - a + (1 - scoreParityBit a q)
abbrev State (V : Type*) := ℕ × Finset V
def raw (b : ℕ) (s : State V) := b+s.1-s.2.card

/-- An earlier center will be compensated if its edge is removed; an
earlier leaf will simply lose that edge. -/
def previous (b k : ℕ) (s : State V) (loss : ℕ) :=
  if 2 ≤ k then raw b s else b-loss

structure Local (b d q k : V → ℕ) (S : V → Finset V) (v : V)
    (s : State V) (old : V → State V) : Prop where
  bound : s.1 ≤ (S v).card
  leaf : k v ≤ 1 → s.1 = 0
  sub : s.2 ⊆ S v
  sep : ∀ w ∈ S v,
    if w ∈ s.2 then red (d v) (raw (b v) s) (q v) ≠
      red (d w) (previous (b w) (k w) (old w) 1) (q w)
    else blue (raw (b v) s) (q v) ≠ blue (previous (b w) (k w) (old w) 0) (q w)

theorem local_center (b d q k : V → ℕ) (S : V → Finset V) (v : V)
    (old : V → State V) (h : 2 ≤ k v) (hb : (S v).card ≤ b v)
    (hd : b v+(S v).card ≤ d v) (hq : q v ≤ 1) :
    ∃ s, Local b d q k S v s old := by
  classical
  obtain ⟨a,R,ha,hR,hf,_⟩ := multiParentLockedChoice (S v) ∅ (d v) (b v) (q v)
    (fun w => blue (previous (b w) (k w) (old w) 0) (q w))
    (fun w => red (d w) (previous (b w) (k w) (old w) 1) (q w))
    hb (by simpa using hd) hq
  have hle : a ≤ (S v).card := by simpa using ha
  refine ⟨(a,R),hle,fun _ => by omega,hR,?_⟩
  intro w hw
  have hh := hf w hw
  dsimp only
  by_cases hr : w ∈ R
  · rw [ite_eq_left hr] at hh ⊢
    have h1 : raw (b v) (a,R) ≤ d v := by dsimp [raw];omega
    have h2 := scoreParityBit_le (raw (b v) (a,R)) (q v)
    have he : red (d v) (raw (b v) (a,R)) (q v) =
        d v+1-blue (raw (b v) (a,R)) (q v) := by unfold red blue;omega
    rw [he]
    exact hh
  · rw [ite_eq_right hr] at hh ⊢
    exact hh

theorem local_leaf (b d q k : V → ℕ) (S : V → Finset V) (v : V)
    (old : V → State V) (h : k v ≤ 1) (hm : (S v).card ≤ k v)
    (hpair : ∀ w ∈ S v, k w ≤ 1 ∧ 1 ≤ b v ∧ 1 ≤ b w ∧ b v ≤ d v ∧ b w ≤ d w ∧
      d v % 2 = d w % 2 ∧ q v = q w ∧ RawPairSafe (d v) (d w) (b v) (b w)) :
    ∃ s, Local b d q k S v s old := by
  classical
  rcases (S v).eq_empty_or_nonempty with hem|⟨w,hw⟩
  · exact ⟨(0,∅),Nat.zero_le _,fun _ => rfl,empty_subset _,by simp [hem]⟩
  have he : S v = {w} := eq_singleton_iff_unique_mem.mpr
    ⟨hw,fun i hi => card_le_one.mp (hm.trans h) i hi w hw⟩
  obtain ⟨hw1,h1,h2,h3,h4,hp,hq,hsafe⟩ := hpair w hw
  by_cases hh : blue (b v) (q v) = blue (b w) (q w)
  · refine ⟨(0,{w}),Nat.zero_le _,fun _ => rfl,he.symm.subset,?_⟩
    intro i hi
    rw [he,mem_singleton] at hi
    subst i
    simp only [mem_singleton_self,ite_true,raw,add_zero,card_singleton,previous,
      ite_eq_right (show ¬ 2 ≤ k w by omega)]
    intro hr
    rw [←hq] at hh hr
    have hob := rawPairObstruction _ _ _ _ (q v) h1 h2 h3 h4 hp hh hr
    rcases hob with z|z|z
    · exact hsafe.1 z.1 z.2
    · exact hsafe.2.1 z.1 z.2
    · exact hsafe.2.2 z.1 z.2
  · refine ⟨(0,∅),Nat.zero_le _,fun _ => rfl,empty_subset _,?_⟩
    intro i hi
    rw [he,mem_singleton] at hi
    subst i
    simpa [raw,previous,show ¬2 ≤ k w by omega] using hh

private def ordered (S : V → Finset V) (height : V → ℕ)
    (hh : ∀ v w, w ∈ S v → height w < height v)
    (f : V → (V → State V) → State V) (v : V) : State V :=
  f v (fun w => if _h : w ∈ S v then ordered S height hh f w else (0,∅))
termination_by height v
decreasing_by exact hh v w _h

theorem choose_ordered (b d q k : V → ℕ) (S : V → Finset V) (height : V → ℕ)
    (hh : ∀ v w, w ∈ S v → height w < height v)
    (hc : ∀ v, ∀ old, ∃ s, Local b d q k S v s old) :
    ∃ y : V → State V, ∀ v, Local b d q k S v (y v) y := by
  classical
  choose f hf using hc
  let solve := ordered S height hh f
  refine ⟨solve,?_⟩
  intro v
  let earlier := fun w => if w ∈ S v then solve w else (0,∅)
  have he : solve v = f v earlier := by
    dsimp only [solve,earlier];rw [ordered];simp
  have h := hf v earlier
  rw [←he] at h
  refine ⟨h.bound,h.leaf,h.sub,?_⟩
  intro w hw
  simpa only [earlier,ite_eq_left hw] using h.sep w hw

#print axioms choose_ordered
#print axioms local_center
#print axioms local_leaf
end
end ClackyTLIR.Stars
