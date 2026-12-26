import Retro
namespace ClackyTLIR.Split
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V]
set_option maxHeartbeats 2500000

variable {G : SimpleGraph V} {p : V → ℕ}
local notation "K" => parityBad G p
local notation "O" => parityOptionalHost G p
local notation "H" => paritySameGraph G
variable {P W Q : Finset V} {u v w x y z : V}

lemma big_gain (h : (O).Adj x y) : gain K O x y=1 := by
  have hn : ¬(K).Adj x y := fun e => h.2.1 e.2.1
  simp [gain,h,hn]

lemma cross_not (h : (O).Adj x y) : ¬(K).Adj x y := fun e => h.2.1 e.2.1

lemma upper_side (hi : p x=1) (hj : p y=0) : ¬(K).Adj x y := by
  intro h;have := h.2.1;omega

lemma low_pair (hi : p x=0) (hj : p y=0) : ¬(O).Adj x y :=
  fun h => h.2.1 (hi.trans hj.symm)

lemma leaf_cost (W : Finset V) (v : V) :
    loss K O W {v} = delta K O W v := by
  simp only [loss,sum_singleton];simp [gain]

lemma pair_cost (W : Finset V) (h : x ≠ y) :
    loss K O W {x,y} = delta K O W x + delta K O W y - 2*gain K O x y := by
  rw [loss_insert _ _ _ (show x ∉ ({y} : Finset V) by simpa using h),leaf_cost,sum_singleton]
  ring

lemma StateCut.wing (hs : StateCut G p P W) (hc : GoodCut G p)
    (hu : u ∈ P) (hx : (O).Adj u x) (hz : delta K O W x=0) :
    dg K u=1 ∧ dg O u=3 := by
  have hp := hs.one hu
  have hx0 := hs.zero hc hu hx
  have h0 : 0 ≤ loss K O W {u,x} := by
    apply hs.test
    · intro i hi h
      simp only [mem_insert,mem_singleton] at hi
      rcases hi with rfl|rfl
      · exact hu
      omega
    · intro i hi
      simp only [mem_insert,mem_singleton] at hi
      rcases hi with rfl|rfl
      · exact active_visible O P hp
      exact visible p hu hx
    rw [sum_insert (by simpa using hx.ne),sum_singleton,hs.toll_zero hu]
    have := hs.two hc x;omega
  rw [pair_cost _ hx.ne,big_gain hx,hz,delta,ite_eq_right (hs.unused hu)] at h0
  have := hs.pos hu;have := hc.four u;omega

lemma StateCut.two_neighbors (hs : StateCut G p P W) (hc : GoodCut G p)
    (hu : u ∈ P) (hx : (O).Adj u x) (hy : (O).Adj u y)
    (hne : x ≠ y) (hn : ¬ (K).Adj x y) :
    2 ≤ delta K O W x + delta K O W y := by
  have hp := hs.one hu
  have hx0 := hs.zero hc hu hx
  have hy0 := hs.zero hc hu hy
  have hxy : x ∉ ({y} : Finset V) := by simpa using hne
  have hux : u ∉ ({x,y} : Finset V) := by simp [hx.ne,hy.ne]
  have h0 : 0 ≤ loss K O W {u,x,y} := by
    apply hs.test
    · intro i hi h
      simp only [mem_insert,mem_singleton] at hi
      rcases hi with rfl|rfl|rfl
      · exact hu
      · omega
      omega
    · intro i hi
      simp only [mem_insert,mem_singleton] at hi
      rcases hi with rfl|rfl|rfl
      · exact active_visible O P hp
      · exact visible p hu hx
      exact visible p hu hy
    rw [sum_insert hux,sum_insert hxy,sum_singleton,hs.toll_zero hu]
    exact (zero_add _).le.trans (Nat.add_le_add (hs.two hc x) (hs.two hc y))
  rw [loss_insert _ _ _ hux,pair_cost _ hne,sum_insert hxy,sum_singleton,big_gain hx,big_gain hy] at h0
  have hz : gain K O x y=0 := by simp [gain,hn,low_pair hx0 hy0]
  have := hs.pay hc hu;omega

#print axioms StateCut.wing
#print axioms StateCut.two_neighbors
end
end ClackyTLIR.Split
