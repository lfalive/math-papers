import RepairRates

namespace RecurrentBasis.Repair

open Filter Finset
open scoped Classical
noncomputable section

def weak (A : Set ℕ) (c : ℝ) := {n | Even n ∧ ¬Regular A c n}

def Few (A : Set ℕ) (c θ : ℝ) := Rate id (amount (weak A c)) θ

def Pair (A : Set ℕ) (s : ℝ) (n : ℕ) :=
  ∃ a b : ℕ, a ∈ A ∧ b ∈ A ∧ a+b=n ∧ (n:ℝ)^s ≤ a ∧ (n:ℝ)^s ≤ b

def bound (s : ℝ) (x : ℕ) := ⌊(x:ℝ)^s⁻¹⌋₊

variable {A : Set ℕ} {c θ s : ℝ}

lemma bound_limit (hl : 0 < s) : Tendsto (bound s) atTop atTop :=
  tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop (inv_pos.mpr hl)).comp
    tendsto_natCast_atTop_atTop)

lemma bound_rate (s : ℝ) : Rate id (bound s) s⁻¹ := by
  refine ⟨1,one_pos,?_⟩
  filter_upwards with n
  rw [one_mul]
  exact Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg n) _)

lemma from_bound (hl : 0 < s) {n x : ℕ} (h : (n:ℝ)^s ≤ x) : n ≤ bound s x := by
  have hh := Real.rpow_le_rpow (by positivity) h (inv_pos.mpr hl).le
  rw [Real.rpow_rpow_inv (Nat.cast_nonneg _) hl.ne'] at hh
  exact Nat.le_floor hh

lemma supports (hf : Few A c θ) (ht : 0 < θ) (hl : 0 < s)
    (hp : ∀ᶠ n in atTop, n ∈ weak A c → Pair A s n) :
    ∃ D ⊆ A, Rate id (amount D) (s⁻¹*θ) ∧
      ∀ᶠ n in atTop, Even n → ¬Regular A c n → Sum D n := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp hp
  let Q (n : ℕ) := M ≤ n ∧ n ∈ weak A c
  have get (n : ℕ) : ∃ a b : ℕ, Q n →
      a ∈ A ∧ b ∈ A ∧ a+b=n ∧ (n:ℝ)^s ≤ a ∧ (n:ℝ)^s ≤ b := by
    by_cases h : Q n
    · obtain ⟨a,b,hb⟩ := hM n h.1 h.2
      exact ⟨a,b,fun _ => hb⟩
    exact ⟨0,0,fun h' => (h h').elim⟩
  choose f g hfg using get
  let D := {x | ∃ n, Q n ∧ (x=f n ∨ x=g n)}
  have hd : D ⊆ A := by
    rintro _ ⟨n,hn,rfl|rfl⟩
    · exact (hfg n hn).1
    exact (hfg n hn).2.1
  have hu (x : ℕ) : amount D x ≤ 2*amount (weak A c) (bound s x) := by
    let E := upto (weak A c) (bound s x)
    have sub : upto D x ⊆ E.image f ∪ E.image g := by
      intro a ha
      obtain ⟨hx,n,hn,he⟩ := mem_filter.mp ha
      have hax : a ≤ x := Nat.le_of_lt_succ (mem_range.mp hx)
      obtain ⟨_,_,_,h1,h2⟩ := hfg n hn
      have hnx : n ≤ bound s x := by
        apply from_bound hl
        apply le_trans _ (Nat.cast_le.mpr hax)
        rcases he with rfl|rfl
        · exact h1
        exact h2
      have he' : n ∈ E := mem_filter.mpr
        ⟨mem_range.mpr (Nat.lt_succ_of_le hnx),hn.2⟩
      exact mem_union.mpr (he.imp
        (fun h => mem_image.mpr ⟨n,he',h.symm⟩)
        (fun h => mem_image.mpr ⟨n,he',h.symm⟩))
    apply (card_le_card sub).trans
    apply (card_union_le _ _).trans
    rw [two_mul]
    exact Nat.add_le_add card_image_le card_image_le
  refine ⟨D,hd,?_,?_⟩
  · have hr := Rate.comp hf (bound_rate s) ht.le (bound_limit hl)
    obtain ⟨C,hC,h⟩ := hr.scale 2 tendsto_id
    refine ⟨C,hC,?_⟩
    filter_upwards [h] with n hh
    exact le_trans (Nat.cast_le.mpr (hu n)) hh
  filter_upwards [eventually_ge_atTop M] with n hn he hw
  have hq : Q n := ⟨hn,he,hw⟩
  exact ⟨f n,⟨n,hq,.inl rfl⟩,g n,⟨n,hq,.inr rfl⟩,(hfg n hq).2.2.1⟩

theorem thin_of_few (ha : Large A) (hc : 0 < c) (ht : 0 < θ) (hl : 2*θ < s)
    (hf : Few A c θ) (hp : ∀ᶠ n in atTop, n ∈ weak A c → Pair A s n) (P : ℕ) :
    ∃ B ⊆ A, (∀ x ∈ A, x ≤ P → x ∈ B) ∧
      (∀ n, Even n → (Sum A n ↔ Sum B n)) ∧
      (∃ M : ℕ, ∀ n ≥ M, Even n → Sum B n) ∧ Joint B := by
  have hs0 : 0 < s := by linarith
  obtain ⟨D,hd,hb,he⟩ := supports hf ht hs0 hp
  have h1 : 0 < s⁻¹*θ := by positivity
  have h2 : s⁻¹*θ < 1/2 := by
    rw [inv_mul_eq_div,div_lt_iff₀ hs0]
    linarith
  obtain ⟨B,hB,_,hs⟩ := thin hd (supply hb h1 h2 ha) (room hb h1 h2 hc he) P
  exact ⟨B,hB,hs⟩

#print axioms Rate.beats
#print axioms price_rate
#print axioms row_rate
#print axioms supply
#print axioms room
#print axioms supports
#print axioms thin_of_few

end
end RecurrentBasis.Repair
