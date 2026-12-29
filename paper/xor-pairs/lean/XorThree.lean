import XorParity

/-! The structure forced by failure of a three-move path. -/
namespace XorOrbit
open Finset

variable {A : Finset ℕ} {b x y z t r s : ℕ}

def Three (A : Finset ℕ) (b : ℕ) (p q : Pair) :=
  ∃ w, edge A b p w ∧ Two A b q w

theorem three_flip {p q : Pair} (h : Three A b p q) (h₁ : q.1 ∈ A) (h₂ : q.2 ∈ A)
    : Three A b q p := by
  obtain ⟨w,hp,_,hq,he⟩ := h
  refine ⟨_,hq,_,hp,back he ?_ ?_⟩
  · obtain ⟨d,_,rfl⟩ := hq
    exact stay d h₁
  · obtain ⟨d,_,rfl⟩ := hq
    exact stay d h₂

/- A failed three-step path forces the s-test to agree along each r-edge,
   and forces it to be constant on vertices missing an r-neighbour. -/
structure Stuck (A : Finset ℕ) (r s x : ℕ) : Prop where
  along : ∀ u ∈ A, u ^^^ r ∈ A → (u ^^^ s ∈ A ↔ u ^^^ r ^^^ s ∈ A)
  holes : ∀ u ∈ A, u ^^^ r ∉ A → (u ^^^ s ∈ A ↔ x ^^^ s ∈ A)

theorem stuck (hb : Fits A b) (hx : x ∈ A) (hy : y ∈ A) (hz : z ∈ A) (ht : t ∈ A)
    (hn : ¬ Three A b (x,y) (z,t)) : Stuck A (x ^^^ y) (z ^^^ t) x := by
  have test {u v : ℕ} (hu : u ∈ A) (hv : v ∈ A) (he : edge A b (x,y) (u,v)) :
      u ^^^ (z ^^^ t) ∈ A ↔ v ^^^ (z ^^^ t) ∈ A := by
    by_contra h
    exact hn ⟨_,he,separate hb hz ht hu hv h⟩
  constructor
  · exact fun u hu hv => test hu hv (same_mask hb hx hu hv (start _ _).symm)
  · intro u hu h
    symm
    apply test hx hu
    refine ⟨y ^^^ u,Nat.xor_lt_two_pow (hb _ hy) (hb _ hu),?_⟩
    have eq : x ^^^ (y ^^^ u) = u ^^^ (x ^^^ y) := by ac_rfl
    simp only [XorMoves.f, start, ite_eq_left hu,eq,ite_eq_right h]

def holes (A : Finset ℕ) (r : ℕ) := A.filter (fun u => u ^^^ r ∉ A)
def core (A : Finset ℕ) (r s : ℕ) := A.filter fun u => u ^^^ r ∈ A ∧ u ^^^ s ∈ A

theorem covered (hr : Stuck A r s x) (hs : Stuck A s r z)
    (hx : x ∈ A) (hxr : x ^^^ r ∈ A) (hn : ¬Period A r) :
    x ^^^ s ∈ A := by
  by_contra h
  have hz := (hs.holes x hx h).mp hxr
  obtain ⟨u,hu,hv⟩ := missing hn
  have hu' : u ^^^ s ∉ A := fun he => h ((hr.holes u hu hv).mp he)
  exact hv ((hs.holes u hu hu').mpr hz)

theorem core_shift (hr : Stuck A r s x) : Period (core A r s) r := by
  intro u hu
  obtain ⟨hu,h₁,h₂⟩ := mem_filter.mp hu
  exact mem_filter.mpr ⟨h₁,by simpa only [cancel] using hu,(hr.along _ hu h₁).mp h₂⟩

theorem holes_shift (hr : Stuck A r s x) (hs : Stuck A s r z) (hxs : x ^^^ s ∈ A) :
    Period (holes A r) s := by
  intro u hu
  obtain ⟨hu,hn⟩ := mem_filter.mp hu
  have he := (hr.holes u hu hn).mpr hxs
  exact mem_filter.mpr ⟨he,fun h => hn ((hs.along _ hu he).mpr h)⟩

theorem cross_even {S T : Finset ℕ} (hS : Period S r) (hT : Period T r) (hn : r ≠ 0)
    (d : ℕ) : Even (cross S T d).card := by
  apply period_even _ hn
  intro u hu
  obtain ⟨hu,hv⟩ := mem_filter.mp hu
  exact mem_filter.mpr ⟨hS _ hu,by rw [show u ^^^ r ^^^ d = u ^^^ d ^^^ r by ac_rfl]; exact hT _ hv⟩

theorem stuck_cut (hc : Cut A b) (hr : Stuck A r s x) (hs : Stuck A s r z)
    (hx : x ∈ A) (hz : z ∈ A) (hxr : x ^^^ r ∈ A) (hzs : z ^^^ s ∈ A)
    (ne : r ≠ 0) (ne' : s ≠ 0) (free : Free A) : False := by
  have hxs := covered hr hs hx hxr (free _ ne)
  have hzr := covered hs hr hz hzs (free _ ne')
  let C := core A r s
  have sub : C ⊆ A := filter_subset _ _
  have hC : C.Nonempty := ⟨x,mem_filter.mpr ⟨hx,hxr,hxs⟩⟩
  have cr : Period C r := core_shift hr
  have cs : Period C s := by
    have eq : C = core A s r := by ext u; simp [C,core,and_comm]
    rw [eq]
    exact core_shift hs
  have hn : C ≠ A := fun e => free _ ne (e ▸ cr)
  obtain ⟨d,_,hd⟩ := hc.2 C sub hC hn
  have ev₁ := cross_even cs (holes_shift hr hs hxs) ne' d
  have ev₂ := cross_even cr (holes_shift hs hr hzr) ne d
  have eq : (C.filter fun u => u ^^^ d ∈ A ∧ u ^^^ d ∉ C) =
      cross C (holes A r) d ∪ cross C (holes A s) d := by
    ext u
    simp only [cross,holes,mem_union,mem_filter,C,core]
    tauto
  have dj : Disjoint (cross C (holes A r) d) (cross C (holes A s) d) := by
    apply disjoint_left.mpr
    intro u hu hv
    obtain ⟨hw,hn⟩ := mem_filter.mp (mem_filter.mp hu).2
    exact (mem_filter.mp (mem_filter.mp hv).2).2 ((hr.holes _ hw hn).mpr hxs)
  rw [eq,card_union_of_disjoint dj] at hd
  exact Nat.not_even_iff_odd.mpr hd (ev₁.add ev₂)

theorem cut_three (hb : Fits A b) (hc : Cut A b) : PairwiseOn A (Three A b) := by
  intro x hx y hy z hz t ht he hf
  by_cases eq : x ^^^ y = z ^^^ t
  · exact ⟨_,same_mask hb hx hz ht eq,_,idle _ _ _,idle _ _ _⟩
  have h : 2 < A.card := by
    by_contra! hn
    have e : ({x,y} : Finset ℕ) = A := eq_of_subset_of_card_le
      (by intro u hu; simp only [mem_insert,mem_singleton] at hu; rcases hu with rfl|rfl <;> assumption)
      (by simpa [he] using hn)
    rw [← e,mem_insert,mem_singleton] at hz ht
    apply eq
    rcases hz with rfl|rfl <;> rcases ht with rfl|rfl <;>
      first | contradiction | exact Nat.xor_comm _ _
  by_contra hn
  have hn' : ¬Three A b (z,t) (x,y) := fun hh => hn (three_flip hh hx hy)
  exact stuck_cut hc (stuck hb hx hy hz ht hn) (stuck hb hz ht hx hy hn') hx hz
    (by simpa only [start]) (by simpa only [start]) (neqmask he) (neqmask hf) (cut_free hc h)

#print axioms three_flip
#print axioms stuck
#print axioms covered
#print axioms core_shift
#print axioms holes_shift
#print axioms cross_even
#print axioms stuck_cut
#print axioms cut_three

end XorOrbit
