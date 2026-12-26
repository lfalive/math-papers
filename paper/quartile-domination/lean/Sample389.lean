import Quart389
import Mathlib.Data.Finset.Powerset

open Finset SimpleGraph
namespace WoW389
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def fall (n k d : ℕ) :=
  if d = 0 then 0 else
  Nat.choose (n-1-d) (k+1) + d * Nat.choose (n-1-d) k

def badAt (S : Finset V) (v : V) := v ∉ S ∧ cnt G v S < 2
instance (S : Finset V) (v : V) : Decidable (badAt G S v) := by
  unfold badAt; infer_instance

theorem add_bad (S : Finset V) :
    gamma G ≤ S.card + (univ.filter (badAt G S)).card := by
  have h : dominates G (S ∪ univ.filter (badAt G S)) := by
    intro v hv
    have ht : v ∉ S := fun he => hv (mem_union_left _ he)
    have hl : 2 ≤ cnt G v S := by
      by_contra! h'
      exact hv (mem_union_right _ (mem_filter.mpr ⟨mem_univ v,ht,h'⟩))
    exact hl.trans (cnt_mono G _ subset_union_left)
  exact (bound G h).trans (card_union_le _ _)

theorem bad_count (v : V) (k : ℕ) (hd : 0 < G.degree v) :
    ((powersetCard (k+1) univ).filter fun S => badAt G S v).card ≤
      fall (Fintype.card V) k (G.degree v) := by
  let N := G.neighborFinset v
  let C := (insert v N)ᶜ
  have hv : v ∉ N := by simp [N]
  have hn : N.card = G.degree v := G.card_neighborFinset_eq_degree v
  have hc : C.card = Fintype.card V - 1 - G.degree v := by
    have e := card_compl_add_card (insert v N)
    rw [card_insert_of_notMem hv,hn] at e
    unfold C
    omega
  let extra := fun u => (powersetCard k C).image (insert u)
  have incl : ((powersetCard (k+1) univ).filter fun S => badAt G S v) ⊆
      powersetCard (k+1) C ∪ N.biUnion extra := by
    intro S h
    obtain ⟨hs,hv',hw⟩ := mem_filter.mp h
    have hsize := (mem_powersetCard.mp hs).2
    have eq : cnt G v S = (S ∩ N).card := by
      unfold cnt
      congr 1
      ext w
      simp [N]
    rw [eq] at hw
    by_cases hb : (S ∩ N).Nonempty
    · obtain ⟨u,hu⟩ := hb
      obtain ⟨huS,huN⟩ := mem_inter.mp hu
      refine mem_union_right _ (mem_biUnion.mpr ⟨u,huN,?_⟩)
      refine mem_image.mpr ⟨S.erase u,mem_powersetCard.mpr ⟨?_,?_⟩,insert_erase huS⟩
      · intro w hw'
        obtain ⟨hne,hwS⟩ := mem_erase.mp hw'
        refine mem_compl.mpr fun he => ?_
        rcases mem_insert.mp he with e|e
        · exact hv' (e ▸ hwS)
        · have hsub : ({w,u} : Finset V) ⊆ S ∩ N := by
            intro z hz
            simp only [mem_insert,mem_singleton] at hz
            rcases hz with rfl|rfl
            · exact mem_inter.mpr ⟨hwS,e⟩
            · exact hu
          have hcard := card_le_card hsub
          rw [card_pair hne] at hcard
          omega
      · rw [card_erase_of_mem huS,hsize,Nat.add_sub_cancel]
    · refine mem_union_left _ (mem_powersetCard.mpr ⟨?_,hsize⟩)
      intro w hw'
      refine mem_compl.mpr fun he => ?_
      rcases mem_insert.mp he with e|e
      · exact hv' (e ▸ hw')
      · exact hb ⟨w,mem_inter.mpr ⟨hw',e⟩⟩
  refine le_trans (card_le_card incl) ((card_union_le _ _).trans ?_)
  have he : (N.biUnion extra).card ≤ N.card * (powersetCard k C).card := by
    refine card_biUnion_le.trans ?_
    simpa only [sum_const,smul_eq_mul] using
      sum_le_sum (s := N) (f := fun u => (extra u).card)
        (g := fun _ => (powersetCard k C).card) (fun _ _ => card_image_le)
  rw [card_powersetCard,hn,hc] at he
  rw [card_powersetCard,hc,fall,ite_eq_right hd.ne']
  exact Nat.add_le_add_left he _

theorem sample (k : ℕ) (hc : G.Connected) (hn : 2 < Fintype.card V) :
    (Fintype.card V).choose (k+1) * gamma G ≤
      (Fintype.card V).choose (k+1) * (k+1) +
      mult G * ∑ d ∈ range (Fintype.card V), fall (Fintype.card V) k d := by
  let _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  let S := powersetCard (k+1) (univ : Finset V)
  have hS : S.card = (Fintype.card V).choose (k+1) := by simp [S]
  have h1 : S.card * gamma G ≤ S.card*(k+1) +
      ∑ s ∈ S, (univ.filter (badAt G s)).card := by
    have he := sum_le_sum (s := S) (f := fun _ => gamma G)
      (g := fun s => k+1+(univ.filter (badAt G s)).card)
      (fun s hs => by simpa only [(mem_powersetCard.mp hs).2] using add_bad G s)
    simpa only [sum_add_distrib,sum_const,smul_eq_mul,mul_add] using he
  rw [hS] at h1
  refine h1.trans (Nat.add_le_add_left ?_ _)
  simp only [card_filter]
  rw [sum_comm]
  have h2 : (∑ v, ∑ s ∈ S, if badAt G s v then 1 else 0) ≤
      ∑ v, fall (Fintype.card V) k (G.degree v) := by
    refine sum_le_sum fun v _ => ?_
    rw [← card_filter]
    exact bad_count G v k (hc.preconnected.degree_pos_of_nontrivial v)
  refine h2.trans ?_
  have hr : ∀ v ∈ univ, G.degree v ∈ range (Fintype.card V) :=
    fun _ _ => mem_range.mpr (degree_lt_card_verts _)
  rw [← sum_fiberwise_of_maps_to' hr (fall (Fintype.card V) k),mul_sum]
  exact sum_le_sum fun d _ => by
    rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ (freq_le G d)
end WoW389
#print axioms WoW389.sample
