import TwoCell389

/-! Stratification by the open neighbourhood of one degree-three root. -/
open Finset SimpleGraph
namespace WoW389.Quotas
open Pri.Arith WoW389.Tree

structure Plan where
  x : ℕ
  y : ℕ
  u : ℕ

def copies (n : ℕ) (p : Plan) :=
  Lottery.choose 3 p.y * Lottery.choose (n-4) p.u

def fixed (p : Plan) := Lottery.initial * (p.x+p.y+p.u) + B p.x p.y

def charge (n : ℕ) (p : Plan) (d i h : ℕ) :=
  expense 3 (n-4) i (1-i) h (d-i-h) p.y p.u (p.x*i)

variable {V : Type} [DecidableEq V] {z : V} {A C X Y : Finset V}
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def patch (z : V) (x : ℕ) := if x=0 then (∅ : Finset V) else {z}
def seed (z : V) (x : ℕ) (q : Finset V × Finset V) := patch z x ∪ (q.1 ∪ q.2)

theorem cnt_add (v : V) (h : Disjoint X Y) : cnt G v (X ∪ Y) = cnt G v X + cnt G v Y := by
  rw [cnt,filter_union,card_union_of_disjoint (h.mono (filter_subset _ _) (filter_subset _ _))]
  rfl

theorem patch_disjoint (ha : z ∉ A) (hc : z ∉ C) (hx : X ⊆ A) (hy : Y ⊆ C) (x : ℕ) :
    Disjoint (patch z x) (X ∪ Y) := by
  have hn : z ∉ X := fun h => ha (hx h)
  have hm : z ∉ Y := fun h => hc (hy h)
  unfold patch
  split <;> simp [hn,hm]

theorem seed_size {p : Plan} (hp : p.x ≤ 1) (hd : Disjoint A C)
    (ha : z ∉ A) (hc : z ∉ C) {q : Finset V × Finset V} (hq : q ∈ picks A C p.y p.u) :
    (seed z p.x q).card = p.x+p.y+p.u := by
  obtain ⟨hx,hy⟩ := mem_product.mp hq
  obtain ⟨hx,hs⟩ := mem_powersetCard.mp hx
  obtain ⟨hy,ht⟩ := mem_powersetCard.mp hy
  have hw : (patch z p.x).card = p.x := by
    rcases (show p.x=0 ∨ p.x=1 by omega) with h|h <;> simp [patch,h]
  rw [seed,card_union_of_disjoint (patch_disjoint ha hc hx hy p.x),hw,
    card_union_of_disjoint (hd.mono hx hy),hs,ht,add_assoc]

theorem seed_mark (v : V) (hne : v ≠ z) (x : ℕ) (q : Finset V × Finset V) :
    mark (seed z x q) v = mark (q.1∪q.2) v := by
  have h : v ∉ patch z x := by unfold patch; split <;> simp [hne]
  simp [mark,seed,h]

variable [Fintype V]

def rest (z : V) := (insert z (G.neighborFinset z))ᶜ
def hit (z v : V) := mark (G.neighborFinset z) v
def around (z v : V) := cnt G v (G.neighborFinset z)
def beyond (z v : V) := cnt G v (rest G z)

theorem separate (z : V) : Disjoint (G.neighborFinset z) (rest G z) :=
  Finset.disjoint_left.mpr fun _ hx hy => mem_compl.mp hy (mem_insert_of_mem hx)

theorem root_out (z : V) : z ∉ rest G z := by simp [rest]

theorem complement_size (hz : G.degree z = 3) :
    (rest G z).card = Fintype.card V - 4 := by
  rw [rest,card_compl,card_insert_of_notMem (by simp),card_neighborFinset_eq_degree,hz]

theorem mark_rest (v : V) (hne : v ≠ z) :
    mark (rest G z) v = 1-hit G z v := by
  by_cases h : v ∈ G.neighborFinset z <;> simp [mark,hit,h,rest,hne]

theorem seed_count {x : ℕ} (hp : x ≤ 1) (v : V) {q : Finset V × Finset V}
    (hx : q.1 ⊆ G.neighborFinset z) (hy : q.2 ⊆ rest G z) :
    cnt G v (seed z x q) = x*hit G z v + cnt G v q.1 + cnt G v q.2 := by
  have hp' : cnt G v (patch z x) = x * hit G z v := by
    rcases (show x=0 ∨ x=1 by omega) with rfl|rfl
    · simp [patch,cnt]
    · by_cases h : G.Adj v z
      · simp [patch,cnt,hit,mark,h.symm,filter_eq_self.mpr (show ∀ w ∈ ({z} : Finset V), G.Adj v w by simpa using h)]
      · have hn : ¬ G.Adj z v := fun he => h he.symm
        simp [patch,cnt,hit,mark,h,hn]
  rw [seed,cnt_add _ _ (patch_disjoint (by simp) (root_out G z) hx hy x),
    cnt_add _ _ ((separate G z).mono hx hy),hp',add_assoc]

theorem row_structure (hz : G.degree z = 3) (v : V) (hne : v ≠ z) :
    hit G z v ≤ 1 ∧ hit G z v + around G z v ≤ 3 ∧
    hit G z v + around G z v + beyond G z v = G.degree v ∧
    (1-hit G z v) + beyond G z v ≤ Fintype.card V - 4 := by
  have h : seed z 1 (G.neighborFinset z,rest G z) = univ := by
    ext w
    simp [seed,patch,rest]
    tauto
  have he := seed_count G (z := z) (by decide : 1 ≤ 1) v
    (q := (G.neighborFinset z,rest G z)) (Subset.refl _) (Subset.refl _)
  have hd : cnt G v univ = G.degree v := by
    rw [cnt,← G.neighborFinset_eq_filter,card_neighborFinset_eq_degree]
  rw [h,hd,one_mul] at he
  have hu := cnt_size G v (G.neighborFinset z)
  rw [card_neighborFinset_eq_degree,hz] at hu
  have hr := cnt_size G v (rest G z)
  rw [mark_rest G v hne,complement_size G hz] at hr
  exact ⟨by unfold hit mark; split <;> decide,hu,he.symm,hr⟩

theorem root_cost {p : Plan} (hp : p.x ≤ 1) {q : Finset V × Finset V}
    (hq : q ∈ picks (G.neighborFinset z) (rest G z) p.y p.u) :
    B (mark (seed z p.x q) z) (cnt G z (seed z p.x q)) = B p.x p.y := by
  obtain ⟨hx,hy⟩ := mem_product.mp hq
  obtain ⟨hx,hs⟩ := mem_powersetCard.mp hx
  obtain ⟨hy,_⟩ := mem_powersetCard.mp hy
  have h1 : z ∉ q.1 := fun h => (by simp : z ∉ G.neighborFinset z) (hx h)
  have h2 : z ∉ q.2 := fun h => root_out G z (hy h)
  have hm : mark (seed z p.x q) z = p.x := by
    rcases (show p.x=0 ∨ p.x=1 by omega) with h|h <;> simp [h,mark,seed,patch,h1,h2]
  have hr : hit G z z = 0 := by simp [hit,mark]
  have ht : cnt G z q.1 = p.y := by
    rw [cnt,filter_eq_self.mpr (fun _ hw => (G.mem_neighborFinset _ _).mp (hx hw)),hs]
  have hc : cnt G z q.2 = 0 := by
    rw [cnt,filter_eq_empty_iff.mpr ?_,card_empty]
    intro w hw ha
    exact Finset.disjoint_left.mp (separate G z) ((G.mem_neighborFinset _ _).mpr ha) (hy hw)
  rw [hm,seed_count G hp z hx hy,hr,mul_zero,zero_add,ht,hc,add_zero]

#print axioms row_structure
#print axioms root_cost
end WoW389.Quotas
