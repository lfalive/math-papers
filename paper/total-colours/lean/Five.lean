import Distinct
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

lemma upper_weight (G : SimpleGraph V) (x : V) : weight (paritySameGraph G) x ≤ 2 := by
  unfold weight;split <;> omega

lemma positive_weight (G : SimpleGraph V) (x : V) : 1 ≤ weight (paritySameGraph G) x := by
  unfold weight;split <;> omega

lemma same_gain (he : (K).Adj u v) : gain K O u v = -1 := by
  have h : ¬(O).Adj u v := fun ho => ho.2.1 he.2.1
  simp [gain,he,h]

lemma top_free (hu : p u=1) (hv : p v=1) (he : ¬(K).Adj u v) : gain K O u v = 0 := by
  have h : ¬(O).Adj u v := fun ho => ho.2.1 (hu.trans hv.symm)
  simp [gain,h,he]

lemma mixed_bound (hu : p u=1) (hx : p x=0) : 0 ≤ gain K O u x := by
  rw [gain,ite_eq_right (upper_side hu hx)];split <;> omega

/-- Two matched endpoints, a further live endpoint and two common
crossing neighbours. Only this test needs the secondary weight. -/
theorem five_flip (hc : GoodCut G p) (ho : Optimal G p)
    (hu : p u=1) (hv : p v=1) (hy : p y=1)
    (hw : p w=0) (hx : p x=0)
    (huy : u ≠ y) (hvy : v ≠ y) (hwx : w ≠ x)
    (he : (K).Adj u v) (hn : ¬ (K).Adj w x)
    (hu1 : (O).Adj u w) (hu2 : (O).Adj u x)
    (hv1 : (O).Adj v w) (hv2 : (O).Adj v x)
    (hy1 : (O).Adj y w)
    (hdu : dg K u=1 ∧ dg O u=3) (hdv : dg K v=1 ∧ dg O v=3)
    (hdy : 1 ≤ dg K y) (hdw : 1 ≤ dg K w) (hdx : dg K x=dg O x) : False := by
  have h1 : u ∉ ({v,y,w,x} : Finset V) := by simp [he.ne,huy,hu1.ne,hu2.ne]
  have h2 : v ∉ ({y,w,x} : Finset V) := by simp [hvy,hv1.ne,hv2.ne]
  have hyx : y ≠ x := by rintro rfl;omega
  have h3 : y ∉ ({w,x} : Finset V) := by simp [hy1.ne,hyx]
  have h4 : w ∉ ({x} : Finset V) := by simpa using hwx
  obtain ⟨hl,hh⟩ := ho {u,v,y,w,x}
  have t1 : ¬ (K).Adj u y := fun h => hvy (sole hdu.1.le he h)
  have t2 : ¬ (K).Adj v y := fun h => huy (sole hdv.1.le he.symm h)
  have le : loss K O ∅ {u,v,y,w,x} ≤ 0 := by
    rw [loss_insert _ _ _ h1,loss_insert _ _ _ h2,loss_insert _ _ _ h3,pair_cost _ hwx]
    simp only [sum_insert h2,sum_insert h3,sum_insert h4,sum_singleton,same_gain he,lower_free hw hx hn,
      big_gain hu1,big_gain hu2,big_gain hv1,big_gain hv2,big_gain hy1,top_free hu hy t1,top_free hv hy t2,
      delta,notMem_empty,ite_false]
    have := hc.four y
    have := hc.four w
    have := mixed_bound (G:=G) hy hx
    omega
  have hm := hh (le_antisymm le hl)
  have gu : weight H u=2 := by
    rw [weight,parity_partition G p,hdu.1,hdu.2];rfl
  have gv : weight H v=2 := by
    rw [weight,parity_partition G p,hdv.1,hdv.2];rfl
  simp only [sum_insert h1,sum_insert h2,sum_insert h3,sum_insert h4,sum_singleton,
    hu,hv,hy,hw,hx,gu,gv,ite_true,Nat.zero_ne_one,Nat.one_ne_zero,ite_false] at hm
  have := positive_weight G y
  have := upper_weight G w
  have := upper_weight G x
  omega

#print axioms five_flip
end
end ClackyTLIR.Split
