import WitnessDP389

/-! Root profiles of a closed neighbourhood. -/
open Finset
namespace WoW389.Lottery.DP
noncomputable section
variable {V : Type} [DecidableEq V] {H : Net V} {A : Finset V} {v : V}

theorem degree_count (hs : simple H) (A : Finset V) :
    ∑ x ∈ A, (nbr H x ∩ A).card = 2 * count H A := by
  let D := arcs H A
  have hd : simple D := hs.sub (filter_subset _ _)
  have h : ∀ x ∈ A, (nbr H x ∩ A).card = degree D x := by
    intro x hx
    rw [← nbr_arcs H hx,card_nbr hd]
  rw [sum_congr rfl h]
  unfold degree ports
  simp_rw [card_filter]
  rw [sum_comm]
  have he : ∀ e ∈ D, ∑ x ∈ A, (if e.1 = x ∨ e.2 = x then 1 else 0 : ℕ) = 2 := by
    rintro ⟨x,y⟩ he
    obtain ⟨he,hx,hy⟩ := mem_filter.mp he
    rw [← card_filter]
    have h : A.filter (fun u => x=u ∨ y=u) = {x,y} := by ext; simp; grind
    change (A.filter (fun u => x=u ∨ y=u)).card = 2
    rw [h]
    simp [hs.ne he]
  rw [sum_congr rfl he,sum_const,nsmul_eq_mul,Nat.cast_id,mul_comm]
  rfl

def many (A : Finset V) (t : V → ℕ) (i : ℕ) := (A.filter fun x => t x = i).card

omit [DecidableEq V] in
theorem five_sum (A : Finset V) (t : V → ℕ) (f : V → ℕ) (g : ℕ → ℕ)
    (h : ∀ u ∈ A, t u ≤ 5 ∧ t u ≠ 3 ∧ f u = g (t u)) :
    ∑ u ∈ A, f u =
      many A t 0*g 0 + many A t 1*g 1 + many A t 2*g 2 + many A t 4*g 4 + many A t 5*g 5 := by
  unfold many
  simp only [card_filter,sum_mul,← sum_add_distrib]
  exact sum_congr rfl fun u hu => by
    obtain ⟨h1,h2,h3⟩ := h u hu
    obtain e|e|e|e|e : t u=0 ∨ t u=1 ∨ t u=2 ∨ t u=4 ∨ t u=5 := by omega
    all_goals simp [h3,e]

def basic (x r s y w : ℕ) := (x+r)*token 1 + s*token 2 + (y+w)*token 5
def atten (x r s y w : ℕ) := x*token 0 + r*token 1 + s*token 2 + y*token 4 + w*token 5

def plain (i : ℕ) := if i=0 then 1 else if i=4 then 5 else i
def deg (i : ℕ) := if i≤1 then 1 else if i=2 then 2 else 0

theorem for_tag (q b : ℕ) (h : q+b ≤ 2) (hb : b ≤ 1) :
    tag q b ≤ 5 ∧ tag q b ≠ 3 ∧ q = deg (tag q b) ∧
      b = damp (tag q b) ∧ tag q 0 = plain (tag q b) := by
  obtain rfl|rfl|rfl : q = 0 ∨ q = 1 ∨ q = 2 := by omega
  all_goals obtain rfl|rfl : b = 0 ∨ b = 1 := by omega
  all_goals norm_num [tag,deg,damp,plain] at *

theorem profile (ha : chain H) (hv : v ∉ A) (hz : nbr H v ⊆ A) :
    ∃ x r s y w : ℕ, A.card = x+r+s+y+w ∧ degree H v = x+y ∧ 2*count H A = x+r+2*s ∧
      emit A (code H A (fun _ => 0)) = basic x r s y w ∧
      emit A (code H A (spike (nbr H v))) = atten x r s y w := by
  let b := spike (nbr H v)
  let t := code H A b
  let c := many A t
  have hfit : fit H A b := fit_given ha hv
  have ht : ∀ u ∈ A, t u ≤ 5 ∧ t u ≠ 3 ∧ (nbr H u ∩ A).card = deg (t u) ∧
      b u = damp (t u) ∧ code H A (fun _ => 0) u = plain (t u) := by
    intro u hu
    have h := hfit u hu
    have h0 : b u ≤ 1 := by unfold b spike; split <;> omega
    exact for_tag _ _ h h0
  have hb : ∀ (f : V → ℕ) (g : ℕ → ℕ), (∀ u ∈ A, f u = g (t u)) →
      ∑ u ∈ A, f u = c 0*g 0 + c 1*g 1 + c 2*g 2 + c 4*g 4 + c 5*g 5 :=
    fun f g h => five_sum A t f g (fun u hu => ⟨(ht u hu).1,(ht u hu).2.1,h u hu⟩)
  refine ⟨c 0,c 1,c 2,c 4,c 5,?_,?_,?_,?_,?_⟩
  · simpa using hb (fun _ => 1) (fun _ => 1) (fun _ _ => rfl)
  · have hh := hb b damp (fun u hu => (ht u hu).2.2.2.1)
    rw [show b = spike (nbr H v) from rfl,spike_sum,inter_eq_left.mpr hz,card_nbr ha.1] at hh
    norm_num [damp] at hh
    exact hh
  · rw [← degree_count ha.1]
    have hh := hb (fun u => (nbr H u ∩ A).card) deg (fun u hu => (ht u hu).2.2.1)
    norm_num [deg] at hh
    omega
  · rw [emit,hb _ (fun i => token (plain i)) (fun u hu => congrArg token (ht u hu).2.2.2.2)]
    norm_num [basic,plain]
    ring
  · exact hb (fun u => token (t u)) token (fun _ _ => rfl)

#print axioms profile
end
end WoW389.Lottery.DP
