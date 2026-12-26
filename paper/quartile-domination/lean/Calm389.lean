import Slope389

/-! Rowwise label splitting outside the finite low-degree audit. -/
open Finset SimpleGraph
namespace WoW389.Lottery
noncomputable section
variable {V : Type} [DecidableEq V] [Fintype V]

omit [Fintype V] in
theorem small_port {H : Net V} {x y : V} (he : (x,y) ∉ H)
    (hc : chain (insert (x,y) H)) : (nbr H x).card ≤ 1 ∧ (nbr H y).card ≤ 1 := by
  have hs := hc.1.sub (subset_insert _ _)
  have hx := hc.2 x
  have hy := hc.2 y
  rw [degree_more he,ite_eq_left (Or.inl rfl)] at hx
  rw [degree_more he,ite_eq_left (Or.inr rfl)] at hy
  rw [card_nbr hs,card_nbr hs]
  omega

omit [Fintype V] in
theorem six_left {H : Net V} {x y v : V} (he : (x,y) ∉ H) (hc : chain (insert (x,y) H))
    {A : Finset V} (hA : 12 ≤ A.card) : 6 ≤ (less A x y \ avoid H x y v).card := by
  obtain ⟨hx,hy⟩ := small_port he hc
  have hs := hc.sub (subset_insert (x,y) H)
  have hv := hs.2 v
  rw [← card_nbr hs.1] at hv
  have h1 := card_union_le (nbr H x) (nbr H y)
  have h2 := card_union_le (nbr H x ∪ nbr H y) (nbr H v)
  have h3 : A.card ≤ (less A x y \ avoid H x y v).card + (avoid H x y v).card + 2 := by
    have h : A ⊆ insert x (insert y ((less A x y \ avoid H x y v) ∪ avoid H x y v)) := by
      intro z hz
      unfold less
      simp
      tauto
    have ha := card_le_card h
    have hb := card_insert_le x (insert y ((less A x y \ avoid H x y v) ∪ avoid H x y v))
    have hd := card_insert_le y ((less A x y \ avoid H x y v) ∪ avoid H x y v)
    have hf := card_union_le (less A x y \ avoid H x y v) (avoid H x y v)
    omega
  unfold avoid at *
  omega

variable (G : SimpleGraph V) [DecidableRel G.Adj]

def calm (F : Finset V) (v : V) := v ∉ F ∧ Disjoint (G.neighborFinset v) F
instance (F : Finset V) (v : V) : Decidable (calm G F v) := by unfold calm; infer_instance

def live (F : Finset V) (v : V) := calm G F v ∧ 3 ≤ G.degree v ∧ G.degree v ≤ 17
instance (F : Finset V) (v : V) : Decidable (live G F v) := by unfold live; infer_instance

def allowed (F : Finset V) (x y : V) :=
  G.Adj x y ∧ live G F x ∧ y ∉ F ∧ ¬live G F y ∧
    ∀ v, live G F v → G.degree v ≤ 4 → G.Adj v x → ¬G.Adj v y

instance (F : Finset V) (x y : V) : Decidable (allowed G F x y) := by
  unfold allowed
  infer_instance

def usable (F : Finset V) (H : Net V) := chain H ∧ ∀ e ∈ H, allowed G F e.1 e.2

theorem usable.sub {F : Finset V} {H D : Net V} (h : usable G F H) (hd : D ⊆ H) :
    usable G F D := ⟨h.1.sub hd,fun _ he => h.2 _ (hd he)⟩

theorem split_cost {F : Finset V} {H : Net V} {x y : V} (he : (x,y) ∉ H)
    (hu : usable G F (insert (x,y) H)) {L : Lin V} (hl : coupled L H) (v : V)
    (hv : G.Adj v x → G.Adj v y → calm G F v → 12 ≤ G.degree v) :
    0 ≤ L (mixed x y (fun S => entry G v (F ∪ S))) := by
  have ha := hu.2 _ (mem_insert_self _ _)
  obtain ⟨hxy,hx,hy,_,_⟩ := ha
  have hu' := hu.1.sub (subset_insert _ _)
  let A := G.neighborFinset v
  let B := less A x y
  have e : ∀ X, mixed x y (fun S => entry G v (F ∪ S)) X =
      ind (x ∈ X ∧ y ∈ X) * delta v x y A (Tree.mark (F ∪ X) v) (hits B (F ∪ X)) :=
    fun X => mixed_formula G v x y X hx.1.1 hy hxy.ne
  rw [funext e]
  by_cases hint : x ∈ A ∧ y ∈ A
  · have hvx : G.Adj v x := (G.mem_neighborFinset _ _).mp hint.1
    have hvy : G.Adj v y := (G.mem_neighborFinset _ _).mp hint.2
    have hdelta : ∀ i k, delta v x y A i k = bend i k := by
      intro i k; rw [delta,ite_eq_right hvx.ne,ite_eq_right hvy.ne,ite_eq_left hint]
    simp_rw [hdelta]
    have hvf : v ∉ F := fun h => disjoint_left.mp hx.1.2
      ((G.mem_neighborFinset _ _).mpr hvx.symm) h
    by_cases hd : Disjoint A F
    · have hz : ∀ X, hits B (F ∪ X) = hits B X := by
        have h : Disjoint B F := hd.mono_left ((erase_subset _ _).trans (erase_subset _ _))
        intro X
        rw [hits,hits,inter_union_distrib_left,disjoint_iff_inter_eq_empty.mp h,empty_union]
      have hm : ∀ X : Finset V, Tree.mark (F ∪ X) v = Tree.mark X v :=
        fun X => by simp [Tree.mark,hvf]
      simp_rw [hz,hm]
      have hl' := hv hvx hvy ⟨hvf,hd⟩
      exact bend_mean hu'.1 hl (by simp [B,less]) (by simp [B,less]) (by simp [B,less,A])
        (six_left he hu.1 (by rwa [show A.card = G.degree v from card_neighborFinset_eq_degree _ _]))
    · obtain ⟨w,hw,hf⟩ := not_disjoint_iff.mp hd
      apply hl.1
      intro X
      have hwx : w ≠ x := fun h => hx.1.1 (h ▸ hf)
      have hwy : w ≠ y := fun h => hy (h ▸ hf)
      refine mul_nonneg (ind_nn _) (bend_nn (by unfold Tree.mark; split <;> omega) ?_)
      exact card_pos.mpr ⟨w,mem_inter.mpr ⟨mem_erase.mpr ⟨hwy,mem_erase.mpr ⟨hwx,hw⟩⟩,
        mem_union_left _ hf⟩⟩
  · apply hl.1
    intro X
    apply mul_nonneg (ind_nn _)
    have h : ∀ k, 0 ≤ diff k - diff (k+1) :=
      fun k => sub_nonneg.mpr (diff_anti (Nat.le_succ _))
    unfold delta
    rw [ite_eq_right hint]
    split
    · split
      · exact h _
      · exact le_rfl
    · split
      · split
        · exact h _
        · exact le_rfl
      · exact le_rfl

#print axioms split_cost
end
end WoW389.Lottery
