import WdCount

open Finset
namespace BinaryDictionary

def Printout (M : ℕ) (A : Finset ℕ) (w : ℕ) : Prop :=
  ∀ j<2*M, w/2^j%(2*M) = tour M A 0 j

variable {M w : ℕ} {A B : Finset ℕ}

theorem append_tour (hm : 0<M) (A : Finset ℕ) (n : ℕ) :
    ∃ w, w/2^n = tour M A 0 n ∧
      ∀ j≤n, w/2^j%(2*M) = tour M A 0 j := by
  induction n with
  | zero =>
    refine ⟨0,by simp [tour],?_⟩
    intro j hj
    simp [show j=0 by omega,tour]
  | succ n ih =>
    obtain ⟨w,hw,ht⟩ := ih
    let y := tour M A 0 n
    have e : ∃ d, gear M A y = y/2+M*d := by
      unfold gear
      split
      · exact ⟨1,by simp⟩
      · exact ⟨0,by simp⟩
    obtain ⟨d,hd⟩ := e
    let z := w+2^(n+1)*M*d
    have hz : z/2^(n+1) = tour M A 0 (n+1) := by
      unfold z
      rw [mul_assoc,Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
        pow_succ,←Nat.div_div_eq_div_mul,hw,tour]
      exact hd.symm
    refine ⟨z,hz,?_⟩
    intro j hj
    rcases lt_or_eq_of_le hj with hj|hj
    · exact (window_eq (Nat.add_mul_mod_self_left w (2^(n+1)*M) d) hj).trans (ht j (by omega))
    · subst j
      rw [hz,Nat.mod_eq_of_lt (tour_range (by omega))]

theorem print_exists (hm : 0<M) (A : Finset ℕ) :
    ∃ w<2^(2*M)*M, Printout M A w := by
  obtain ⟨w,hw,ht⟩ := append_tour hm A (2*M-1)
  have hp : 2^(2*M)*M=2*M*2^(2*M-1) := by
    calc
      _ = 2^(2*M-1+1)*M := by rw [Nat.sub_add_cancel (by omega)]
      _ = _ := by rw [pow_succ]; ring
  refine ⟨w,?_,fun j hj => ht j (by omega)⟩
  rw [hp,←Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _),hw]
  exact tour_range (by omega)

theorem wrap_tour (hm : 0<M) (hc : circuit M A = range (2*M)) :
    tour M A 0 (2*M)=0 := by
  obtain ⟨n,hn,he⟩ := tour_back A (show 0<2*M by omega)
  rw [←tour_first] at he
  by_cases h : n+1<2*M
  · have hi : Set.InjOn (tour M A 0) ↑(range (2*M)) :=
      card_image_iff.mp (congrArg Finset.card hc)
    have he' := hi (mem_range.mpr h) (mem_range.mpr (show 0<2*M by omega)) he
    omega
  rwa [show 2*M=n+1 by omega]

theorem print_unique (hm : 0<M) (ha : A∈successful M) (hb : B∈successful M)
    (ea : Printout M A w) (eb : Printout M B w) : A=B := by
  obtain ⟨h1,h2⟩ := mem_filter.mp ha
  obtain ⟨h3,h4⟩ := mem_filter.mp hb
  have eq (j) (hj : j≤2*M) : tour M A 0 j = tour M B 0 j := by
    rcases lt_or_eq_of_le hj with h|h
    · exact (ea j h).symm.trans (eb j h)
    · rw [h,wrap_tour hm h2,wrap_tour hm h4]
  ext i
  by_cases h : i<M
  · have hmem : 2*i ∈ circuit M A := by rw [h2,mem_range];omega
    obtain ⟨j,hj,he⟩ := mem_image.mp hmem
    rw [mem_range] at hj
    have h' := eq (j+1) hj
    rw [tour,tour,←eq j hj.le,he] at h'
    simp only [gear,show 2*i/2=i by omega,show 2*i%2=0 by omega,iff_true] at h'
    by_cases a : i∈A <;> by_cases b : i∈B <;> simp [a,b] at h' ⊢ <;> omega
  · have a : i∉A := fun hi => h (mem_range.mp (mem_powerset.mp h1 hi))
    have b : i∉B := fun hi => h (mem_range.mp (mem_powerset.mp h3 hi))
    simp [a,b]

theorem read_all (h : ℕ) (hm : 2^h=2*M) (hh : 0<h)
    (ha : A∈successful M) (he : Printout M A w) : Dictionary h (length h) w := by
  intro a hx
  rw [hm] at hx
  have hmem : a∈circuit M A := by rw [(mem_filter.mp ha).2,mem_range];exact hx
  obtain ⟨j,hj,hj'⟩ := mem_image.mp hmem
  rw [mem_range] at hj
  exact ⟨j,by unfold length;omega,by rw [hm,he j hj,hj']⟩

end BinaryDictionary

#print axioms BinaryDictionary.append_tour
#print axioms BinaryDictionary.print_exists
#print axioms BinaryDictionary.wrap_tour
#print axioms BinaryDictionary.print_unique
#print axioms BinaryDictionary.read_all
