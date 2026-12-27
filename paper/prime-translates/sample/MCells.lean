import MShells

open Finset Real PrimePairSieve PrimePairSieve.Critical
open scoped Classical
noncomputable section
namespace Pool

def cell (S : Finset ℕ) (n : ℕ) :=
  (range (period S)).filter fun a => ∀ q ∈ S, q ∣ a ↔ q ∣ n

def evenReps (S : Finset ℕ) := (range (period S)).filter Even
def cells (S : Finset ℕ) := (evenReps S).image (cell S)

variable {S : Finset ℕ} {n a : ℕ}

lemma cell_self (hn : n ∈ evenReps S) : n ∈ cell S n :=
  mem_filter.mpr ⟨(mem_filter.mp hn).1,fun _ _ => Iff.rfl⟩

lemma cell_eq (ha : a ∈ cell S n) : cell S a = cell S n := by
  ext b
  simp only [cell,mem_filter]
  refine and_congr_right fun _ => forall_congr' fun q => forall_congr' fun hq => ?_
  exact iff_congr Iff.rfl ((mem_filter.mp ha).2 q hq)

lemma cell_shell (hs : Good S) (ht : 2 ∈ S) (hn : n ∈ evenReps S) :
    Shell (period S) (cell S n) := by
  refine ⟨⟨n,cell_self hn⟩,fun a ha => mem_range.mp (mem_filter.mp ha).1,?_,?_⟩
  · intro a ha
    exact even_iff_two_dvd.mpr (((mem_filter.mp ha).2 2 ht).mpr
      (even_iff_two_dvd.mp (mem_filter.mp hn).2))
  intro p hp a ha
  refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (positive hs)),fun q hq => ?_⟩
  have hc : p.Coprime q := Nat.coprime_prod_right_iff.mp hp q hq
  have he := (hs q hq).coprime_iff_not_dvd.mp hc.symm
  rw [(Nat.mod_modEq _ _).dvd_iff (factor hq),(hs q hq).dvd_mul,or_iff_right he]
  exact (mem_filter.mp ha).2 q hq

lemma cells_shell (hs : Good S) (ht : 2 ∈ S) :
    ∀ T ∈ cells S, Shell (period S) T := by
  intro T hT
  obtain ⟨n,hn,rfl⟩ := mem_image.mp hT
  exact cell_shell hs ht hn

lemma cells_disjoint (S : Finset ℕ) :
    ∀ U ∈ cells S, ∀ V ∈ cells S, U ≠ V → Disjoint U V := by
  intro U hU V hV hne
  obtain ⟨n,_,rfl⟩ := mem_image.mp hU
  obtain ⟨m,_,rfl⟩ := mem_image.mp hV
  exact disjoint_left.mpr fun a ha hb => hne ((cell_eq ha).symm.trans (cell_eq hb))

lemma cells_cover (hs : Good S) (ht : 2 ∈ S) :
    (cells S).biUnion id = evenReps S := by
  ext a
  constructor
  · intro ha
    obtain ⟨T,hT,ha⟩ := mem_biUnion.mp ha
    have h := cells_shell hs ht T hT
    exact mem_filter.mpr ⟨mem_range.mpr (h.small a ha),h.even a ha⟩
  · exact fun ha => mem_biUnion.mpr ⟨cell S a,mem_image_of_mem _ ha,cell_self ha⟩

lemma compatible_cell (hs : Good S) (n : ℕ) :
    compatible (period S) (cell S n) 1 =
      (range (period S)).filter fun a => ∀ q ∈ S, (q ∣ a ↔ q ∣ n) ∧ a % q ≠ 1 := by
  ext a
  simp only [compatible,cell,mem_filter]
  constructor
  · rintro ⟨⟨ha,hb⟩,hc⟩
    refine ⟨ha,fun q hq => ⟨hb q hq,?_⟩⟩
    have he := hc q (hs q hq) (factor hq)
    rw [Nat.ModEq,Nat.mod_eq_of_lt (hs q hq).one_lt] at he
    exact Ne.symm he
  · rintro ⟨ha,hb⟩
    refine ⟨⟨ha,fun q hq => (hb q hq).1⟩,fun q hq hd => ?_⟩
    have hm : q ∈ S := by
      by_contra hh
      have hc := away hs hq hh
      exact hq.ne_one ((Nat.gcd_eq_left hd).symm.trans hc.gcd_eq_one)
    rw [Nat.ModEq,Nat.mod_eq_of_lt hq.one_lt]
    exact Ne.symm (hb q hm).2

end Pool
