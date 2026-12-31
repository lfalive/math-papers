import ColourPlan
import ColourBands
import ColourCount
import ColourAdvance

namespace FiveColours

open Sieve Finset

def Row (k n : ℕ) := 2^k≤n ∧ n<2*2^k ∧ Even n

lemma band_test {k : ℕ} (hk : 16 ≤ k) (hu : k < 20) : checkBand k = true := by
  rcases show k=16 ∨ k=17 ∨ k=18 ∨ k=19 by omega with rfl|rfl|rfl|rfl
  · exact checked16
  · exact checked17
  · exact checked18
  exact checked19

lemma code_range {i j : ℕ} (h : (i,j) ∈ codes) : i<5 ∧ j<5 := by
  have H : codes.all (fun p ↦ decide (p.1<5 ∧ p.2<5)) := by decide
  exact of_decide_eq_true (List.all_eq_true.mp H (i,j) h)

lemma supply {k n i j : ℕ} {b : Bool}
    (hk : 16 ≤ k) (hu : k < 20) (hn : Row k n)
    (hp : (i,j) ∈ codes) (hc : n%5=(i+j)%5) (hm : b=true → n∉misses) :
    gain k i j b ≤ (rows (small k i j) sieved n).card := by
  unfold gain
  split
  · rename_i h
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨hb,rfl⟩,rfl⟩,rfl⟩ := h
    exact count_extra hn.1 hn.2.1 hn.2.2 hc (hm hb) checked_extra
  exact count_lower hk hu hn.1 hn.2.1 hn.2.2 hc
    (List.all_eq_true.mp (band_test hk hu) (i,j) hp)

def excluded (n i j : ℕ) (F U : List ℕ) :=
  (((rules n F U).filter (Linear.test i j)).map (Linear.representative n)).toFinset

lemma low_cost (n i j : ℕ) (F U : List ℕ) :
    (excluded n i j F U).card ≤ fee i j n F U := by
  unfold excluded fee
  apply (List.toFinset_card_le _).trans_eq
  rw [List.length_map]

lemma away_of_outside {n i j p q x : ℕ} {F U : List ℕ}
    (hp : p ∉ excluded n i j F U) (hs : p+q=n) (hl : p<q)
    (hx : x=p ∨ x=q) (hc : x%5=i ∨ x%5=j) :
    Away x (rules n F U) := by
  intro e he h
  apply hp
  refine List.mem_toFinset.mpr (List.mem_map.mpr ⟨e,List.mem_filter.mpr
    ⟨he,Linear.passes h hc⟩,?_⟩)
  rw [Linear.representative,Linear.value h]
  omega

def ValidPair (k n x y : ℕ) :=
  x.Prime ∧ y.Prime ∧ x+y=n ∧ 2*x < 2^k

lemma choose_row {k n i j : ℕ} {b : Bool} {F U : List ℕ}
    (hk : 16 ≤ k) (hu : k < 20) (hn : Row k n)
    (hp : (i,j) ∈ codes) (hc : n%5=(i+j)%5) (hm : b=true → n∉misses)
    (hf : fee i j n F U < gain k i j b) :
    ∃ x y, x%5=i ∧ y%5=j ∧ x≠y ∧ x+y=n ∧
      Away x (rules n F U) ∧ Away y (rules n F U) ∧
      (ValidPair k n x y ∨ ValidPair k n y x) := by
  obtain ⟨p,hp',he⟩ := exists_mem_notMem_of_card_lt_card
    ((lt_of_le_of_lt (low_cost n i j F U) hf).trans_le (supply hk hu hn hp hc hm))
  obtain ⟨hsmall,q,hq,hs⟩ := mem_filter.mp hp'
  obtain ⟨hi,hj⟩ := code_range hp
  obtain ⟨hp0,hl,hr⟩ := small_prime hi hj hsmall
  have hlt : p<q := by have := hn.1; omega
  have hv : ValidPair k n p q := ⟨hp0,(sieved_prime hq).2.2,hs,hl⟩
  have ap := away_of_outside he hs hlt (Or.inl rfl) hr
  have hi' : (p%5=i ∧ q%5=j) ∨ (p%5=j ∧ q%5=i) := by omega
  have aq := away_of_outside he hs hlt (Or.inr rfl) (by omega)
  rcases hi' with h|h
  · exact ⟨p,q,h.1,h.2,hlt.ne,hs,ap,aq,Or.inl hv⟩
  exact ⟨q,p,h.2,h.1,hlt.ne',by omega,aq,ap,Or.inr hv⟩

#print axioms supply
#print axioms low_cost
#print axioms away_of_outside
#print axioms choose_row
end FiveColours
