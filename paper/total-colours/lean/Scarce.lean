import Turn
namespace ClackyTLIR.Split
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V]
set_option maxHeartbeats 2500000
variable {H : SimpleGraph V} [DecidableRel H.Adj] {p : V → Bool}
variable {u v w x y a b : V}


def TwinFans (H : SimpleGraph V) (u v w : V) : Prop :=
  dg H u=4 ∧ dg H v=4 ∧ dg H w=4 ∧ H.Adj u v ∧ H.Adj u w ∧ H.Adj v w ∧
  ∃ a b c d, H.Adj u a ∧ H.Adj u b ∧ H.Adj a b ∧ H.Adj v c ∧ H.Adj v d ∧ H.Adj c d ∧
    dg H a=4 ∧ dg H b=4 ∧ dg H c=4 ∧ dg H d=4 ∧
    a ≠ v ∧ b ≠ v ∧ a ≠ w ∧ b ≠ w ∧ c ≠ u ∧ d ≠ u ∧ c ≠ w ∧ d ≠ w

def NoTwinFans (H : SimpleGraph V) := ∀ u v w, ¬ TwinFans H u v w

structure Short (H : SimpleGraph V) [DecidableRel H.Adj] (p : V → Bool) (u w : V) : Prop where
  use : H.Adj u w
  fit : Fit H p u
  one : p u=true
  zero : p w=false
  two : ∃ a b, Touch H p u a ∧ Touch H p u b ∧ a ≠ b ∧ a ≠ w ∧ b ≠ w

lemma same_only (hs : (sameNeighbors H p w).card ≤ 1) (h : H.Adj w a) (ht : H.Adj w b)
    (ha : p a=p w) (hb : p b=p w) : a=b :=
  card_le_one.mp hs _ (mem_filter.mpr ⟨(H.mem_neighborFinset _ _).mpr h,ha.symm⟩)
    _ (mem_filter.mpr ⟨(H.mem_neighborFinset _ _).mpr ht,hb.symm⟩)

lemma spare (h : Short H p u w) (hs : (sameNeighbors H p w).card ≤ 1) :
    ∃ a b, Touch H p u a ∧ Touch H p u b ∧ a ≠ b ∧ a ≠ w ∧ ¬ H.Adj a w := by
  obtain ⟨a,b,ha,hb,hn,hw,hv⟩ := h.two
  by_cases he : H.Adj a w
  · exact ⟨b,a,hb,ha,hn.symm,hv,fun f => hn (same_only hs he.symm f.symm
      (ha.2.1.trans h.zero.symm) (hb.2.1.trans h.zero.symm))⟩
  exact ⟨a,b,ha,hb,hn,hw,he⟩

lemma two_slots (ht : Tied H p a) (ha : p a=false)
    (hb : H.Adj a b) (hx : H.Adj a x) (hy : H.Adj a y)
    (hb0 : p b=false) (hx0 : p x=false) (hy0 : p y=false)
    (hbx : b ≠ x) (hby : b ≠ y) (hxy : x ≠ y) : False := by
  have sub : ({b,x,y} : Finset V) ⊆ sameNeighbors H p a := by
    intro i hi
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl <;> simp [sameNeighbors,hb,hx,hy,ha,hb0,hx0,hy0]
  have hh := card_le_card sub
  rw [ht.eq,ht.2] at hh
  simp [hbx,hby,hxy] at hh

lemma fit_pos (hf : Fit H p u) : 1 ≤ (sameNeighbors H p u).card := by
  have := sameCutDegree H p u;unfold Fit at hf;omega

lemma feeds (hp : Best H p) (hc : Cheap H p) (hu : Short H p u w) (hv : Short H p v w)
    (he : u ≠ v) (hn : ¬ H.Adj u v) (hf : Fit H p w) :
    ∃ x, Touch H p v x ∧ H.Adj w x := by
  obtain ⟨a,b,ha,hb,hab,haw,han⟩ := spare hu (by
    have := sameCutDegree H p w;unfold Fit at hf;omega)
  have he' := turn_other hu.one ha hu.use hu.zero haw.symm han
  have hh : Tied H (turn p u a) w := ⟨hf.1,by rw [hf.2] at he';omega⟩
  by_contra! h
  have hi (x : V) (hx : Touch H p v x) (hxw : x ≠ w) : H.Adj a x :=
    obstruct hp hc hu.fit hu.one ha hv.one hv.fit he.symm hn hh hu.zero
       haw.symm hv.use hx hxw (h x hx)
  obtain ⟨x,y,hx,hy,hxy,hxw,hyw⟩ := hv.two
  have hbn : ¬ H.Adj b v :=
    noncompeting hp hc hu.fit hu.one hb hv.one (fit_pos hv.fit) hv.fit.1.le he.symm hn
  exact two_slots ha.2.2 ha.2.1 (touch_pair hp hu.fit hu.one ha hb hab)
    (hi _ hx hxw) (hi _ hy hyw) hb.2.1 hx.2.1 hy.2.1
    (fun e => hbn (e.symm ▸ hx.1.symm)) (fun e => hbn (e.symm ▸ hy.1.symm)) hxy

lemma short_fit (hp : Best H p) (hc : Cheap H p) (hu : Short H p u w)
    (hs : (sameNeighbors H p w).card=1) (hd : H.degree w ≤ 4) : Fit H p w := by
  obtain ⟨a,_,ha,_,_,hw,hn⟩ := spare hu hs.le
  exact (pin hp hc hu.fit hu.one ha hu.use hu.zero hw.symm hn hs.ge hd).1

theorem short_pair (hp : Best H p) (hc : Cheap H p)
    (hu : Short H p u w) (hv : Short H p v w)
    (hs : (sameNeighbors H p w).card=1) (hd : H.degree w ≤ 4) : u=v ∨ (H.Adj u v ∧ TwinFans H u v w) := by
  by_cases hne : u=v
  · exact Or.inl hne
  right
  have hw := short_fit hp hc hu hs hd
  by_cases h : H.Adj u v
  · obtain ⟨a,b,ha,hb,hab,haw,hbw⟩ := hu.two
    obtain ⟨c,d,hc',hd',hcd,hcw,hdw⟩ := hv.two
    refine ⟨h,?_⟩
    simp only [TwinFans,dg_eq]
    refine ⟨hu.fit.1,hv.fit.1,hw.1,h,hu.use,hv.use,a,b,c,d,ha.1,hb.1,
      touch_pair hp hu.fit hu.one ha hb hab,hc'.1,hd'.1,touch_pair hp hv.fit hv.one hc' hd' hcd,
      ha.2.2.1,hb.2.2.1,hc'.2.2.1,hd'.2.2.1,?_,?_,haw,hbw,?_,?_,hcw,hdw⟩
    all_goals
      intro e
      have he := congrArg p e
      simp only [ha.2.1,hb.2.1,hc'.2.1,hd'.2.1,hv.one,hu.one] at he
      contradiction
  obtain ⟨x,hx,hxw⟩ := feeds hp hc hu hv hne h hw
  obtain ⟨y,hy,hyw⟩ := feeds hp hc hv hu (Ne.symm hne) (fun e => h e.symm) hw
  have eq := same_only hs.le hxw hyw (hx.2.1.trans hu.zero.symm) (hy.2.1.trans hu.zero.symm)
  subst x
  exact (noncompeting hp hc hu.fit hu.one hy hv.one (fit_pos hv.fit) hv.fit.1.le (Ne.symm hne) h hx.1.symm).elim

#print axioms short_pair
#print axioms short_fit
#print axioms feeds
end
end ClackyTLIR.Split
