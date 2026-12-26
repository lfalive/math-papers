import AvMate389

/-! Separating equal and opposite labels in two lists of free mates. -/
open Finset SimpleGraph
namespace WoW389.Anchor.Mates
noncomputable section
open Lottery
variable {V : Type} [DecidableEq V] {G : SimpleGraph V}
variable (M : Mates G) {A B : Finset V} {x : V}

def minus (A B : Finset V) := A.filter fun x => x ∉ B ∧ M.p x ∉ B
def opposite (A B : Finset V) := A.filter fun x => M.p x ∈ B

theorem minus_sub (A B : Finset V) : M.minus A B ⊆ A := filter_subset _ _
theorem opp_sub (A B : Finset V) : M.opposite A B ⊆ A := filter_subset _ _

theorem flip_opp (A B : Finset V) :
    (M.opposite A B).image M.p = M.opposite B A := by
  ext y
  constructor
  · intro h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    exact mem_filter.mpr ⟨(mem_filter.mp hx).2,by rw [M.back]; exact (mem_filter.mp hx).1⟩
  · intro h
    obtain ⟨hy,hx⟩ := mem_filter.mp h
    exact mem_image.mpr ⟨M.p y,mem_filter.mpr ⟨hx,by rwa [M.back]⟩,M.back y⟩

theorem opp_card (A B : Finset V) :
    (M.opposite A B).card = (M.opposite B A).card := by
  rw [← M.flip_opp A B,card_image_of_injective _ M.inj]

omit [DecidableEq V] in
theorem remote_sub {D E : Finset V} (h : M.remote A B) (hd : D ⊆ A) (he : E ⊆ B) :
    M.remote D E := fun x hx =>
  ⟨fun h' => (h x (hd hx)).1 (he h'),fun h' => (h x (hd hx)).2 (he h')⟩

omit [DecidableEq V] in
theorem clean_sub {D : Finset V} (h : M.clean A) (hd : D ⊆ A) :
    M.clean D := fun x hx h' => h x (hd hx) (hd h')

theorem minus_remote (A B : Finset V) : M.remote (M.minus A B) B :=
  fun _ hx => (mem_filter.mp hx).2

theorem shared_remote (ha : M.clean A) (hb : M.clean B) :
    M.remote (A ∩ B) (M.opposite A B) := by
  intro y hy
  obtain ⟨h1,h2⟩ := mem_inter.mp hy
  exact ⟨fun h => hb _ h2 (mem_filter.mp h).2,fun h => ha _ h1 (mem_filter.mp h).1⟩

theorem opp_remote (ha : M.clean A) :
    M.remote (M.opposite A B) (M.minus A B) := by
  intro y hy
  obtain ⟨h1,h2⟩ := mem_filter.mp hy
  exact ⟨fun h => (mem_filter.mp h).2.2 h2,fun h => ha _ h1 (mem_filter.mp h).1⟩

theorem opp_remote_rev (A B : Finset V) :
    M.remote (M.opposite A B) (M.minus B A) := by
  intro y hy
  obtain ⟨h1,h2⟩ := mem_filter.mp hy
  exact ⟨fun h => (mem_filter.mp h).2.1 h1,fun h => (mem_filter.mp h).2.2 (by rwa [M.back])⟩


theorem split_sum (A : Finset V) (hb : M.clean B) (f : V → ℕ) :
    ∑ v ∈ A, f v = ∑ v ∈ A ∩ B, f v +
      ∑ v ∈ M.opposite A B, f v + ∑ v ∈ M.minus A B, f v := by
  have h : A = (A ∩ B ∪ M.opposite A B) ∪ M.minus A B := by
    ext y
    simp only [minus,opposite,mem_union,mem_inter,mem_filter]
    tauto
  have hd : Disjoint (A ∩ B) (M.opposite A B) :=
    disjoint_left.mpr fun y h1 h2 => hb _ (mem_inter.mp h1).2 (mem_filter.mp h2).2
  have he : Disjoint (A ∩ B ∪ M.opposite A B) (M.minus A B) := by
    refine disjoint_left.mpr ?_
    intro y h1 h2
    obtain ⟨_,hy,hp⟩ := mem_filter.mp h2
    rcases mem_union.mp h1 with h|h
    · exact hy (mem_inter.mp h).2
    · exact hp (mem_filter.mp h).2
  conv_lhs => rw [h,sum_union he,sum_union hd]

theorem split_card (A : Finset V) (hb : M.clean B) :
    A.card = (A∩B).card + (M.opposite A B).card + (M.minus A B).card := by
  simpa using M.split_sum A hb (fun _ => 1)

theorem split_hits (A : Finset V) (hb : M.clean B) (X : Finset V) :
    Lottery.hits A X = Lottery.hits (A ∩ B) X +
      Lottery.hits (M.opposite A B) X + Lottery.hits (M.minus A B) X := by
  simpa [Lottery.hits] using M.split_sum A hb (fun v => if v ∈ X then 1 else 0)

theorem dual_hits (A : Finset V) {X : Finset V} (h : M.trial X) :
    Lottery.hits (A.image M.p) X + Lottery.hits A X = A.card := by
  have e : A.image M.p ∩ X = (A \ X).image M.p := by
    ext y
    constructor
    · intro hy
      obtain ⟨he,hx⟩ := mem_inter.mp hy
      obtain ⟨x,hx',rfl⟩ := mem_image.mp he
      exact mem_image.mpr ⟨x,mem_sdiff.mpr ⟨hx',(h x).mp hx⟩,rfl⟩
    · intro hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      exact mem_inter.mpr ⟨mem_image_of_mem _ (mem_sdiff.mp hx).1,(h x).mpr (mem_sdiff.mp hx).2⟩
  rw [Lottery.hits,Lottery.hits,e,card_image_of_injective _ M.inj]
  exact card_sdiff_add_card_inter _ _

theorem opposite_hits (A B : Finset V) {X : Finset V} (h : M.trial X) :
    Lottery.hits (M.opposite B A) X =
      (M.opposite A B).card - Lottery.hits (M.opposite A B) X := by
  have e := M.dual_hits (M.opposite A B) h
  rw [M.flip_opp] at e
  omega

#print axioms opposite_hits
end
end WoW389.Anchor.Mates
