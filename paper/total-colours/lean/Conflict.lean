import Sides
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

lemma insert_two {s : Finset V} (W : Finset V) (hu : u ∉ s)
    (hx : (O).Adj u x) (hw : (O).Adj u w) (hn : x ≠ w)
    (ha : x ∈ s) (hb : w ∈ s) (hk : ∀ z ∈ s, ¬ (K).Adj u z) :
    loss K O W (insert u s) ≤ loss K O W s + delta K O W u - 4 := by
  have ht : ({x,w} : Finset V) ⊆ s := by
    intro i hi
    exact (mem_insert.mp hi).elim (fun h => h.symm ▸ ha) (fun h => (mem_singleton.mp h).symm ▸ hb)
  have hh := loss_bound W hu hk ht (show ∀ z ∈ ({x,w} : Finset V), (O).Adj u z by
    intro z hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl
    · exact hx
    exact hw)
  rw [show ({x,w} : Finset V).card=2 by simp [hn]] at hh
  omega

lemma lower_free (h : p x=0) (h' : p y=0) (hn : ¬(K).Adj x y) :
    gain K O x y = 0 := by simp [gain,hn,low_pair h h']

theorem no_conflict (hs : StateCut G p P W) (hc : GoodCut G p)
    (hu : pointed K O P W u w) (hv : pointed K O P W v w)
    (hw : 1 ≤ dg K w) (huv : u ≠ v) (he : ¬(K).Adj u v)
    (hx : closedAt K O W u x) (hy : closedAt K O W v y)
    (hxw : x ≠ w) (hyw : y ≠ w) (hxy : x ≠ y)
    (nx : ¬(K).Adj x w) (ny : ¬(K).Adj y w) (nxy : ¬(K).Adj x y)
    (tx : toll K (hidden O p P) W x ≤ 1) (ty : toll K (hidden O p P) W y ≤ 1) :
    False := by
  obtain ⟨huw,hf,hn⟩ := pointed_data hu
  have hvw := (pointed_data hv).1
  have pu := hs.one hu.1
  have pv := hs.one hv.1
  have pw := hs.zero hc hu.1 huw
  have px := hs.zero hc hu.1 hx.1
  have py := hs.zero hc hv.1 hy.1
  have ux : u ≠ x := hx.1.ne
  have uy : u ≠ y := by rintro rfl;omega
  have vx : v ≠ x := by rintro rfl;omega
  have vy : v ≠ y := hy.1.ne
  have hn1 : u ∉ ({v,x,y,w} : Finset V) := by simp [huv,ux,uy,huw.ne]
  have hn2 : v ∉ ({x,y,w} : Finset V) := by simp [vx,vy,hvw.ne]
  have hn3 : x ∉ ({y,w} : Finset V) := by simp [hxy,hxw]
  have hn4 : y ∉ ({w} : Finset V) := by simpa using hyw
  have h0 : 0 ≤ loss K O W {u,v,x,y,w} := by
    apply hs.test
    · intro i hi hp
      simp only [mem_insert,mem_singleton] at hi
      rcases hi with rfl|rfl|rfl|rfl|rfl
      · exact hu.1
      · exact hv.1
      all_goals omega
    · intro i hi
      simp only [mem_insert,mem_singleton] at hi
      rcases hi with rfl|rfl|rfl|rfl|rfl
      · exact active_visible O P pu
      · exact active_visible O P pv
      · exact visible p hu.1 hx.1
      · exact visible p hv.1 hy.1
      exact visible p hu.1 huw
    rw [sum_insert hn1,sum_insert hn2,sum_insert hn3,sum_insert hn4,sum_singleton,
      hs.toll_zero hu.1,hs.toll_zero hv.1]
    have tw : toll K (hidden O p P) W w ≤ 1 := free_toll hf hn (hc.four w)
    omega
  have h1 := insert_two W hn1 hx.1 huw hxw (by simp) (by simp) (by
    intro z hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl|rfl|rfl
    · exact he
    · exact upper_side pu px
    · exact upper_side pu py
    exact upper_side pu pw)
  have h2 := insert_two W hn2 hy.1 hvw hyw (by simp) (by simp) (by
    intro z hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl|rfl
    · exact upper_side pv px
    · exact upper_side pv py
    exact upper_side pv pw)
  have h3 : loss K O W {x,y,w} ≤ 2 := by
    rw [loss_insert _ _ _ hn3,pair_cost _ hyw,sum_insert hn4,sum_singleton,
      closed_value hc hx,closed_value hc hy,lower_free px py nxy,lower_free px pw nx,lower_free py pw ny]
    have := hc.four w
    rw [delta,ite_eq_right hn]
    omega
  have hu' := hs.pay hc hu.1
  have hv' := hs.pay hc hv.1
  omega

#print axioms no_conflict
end
end ClackyTLIR.Split
