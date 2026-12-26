import RateLow389

/-! A constant price on rows of degree at most two removes the minimum
degree assumption from the potential argument. -/
open Finset SimpleGraph
namespace WoW389.Lottery
noncomputable section
open Pri.Arith

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {F : Finset V} {R : Lin V} {x : V} {T : Type} {B : Pool T} {D : T → Net V}
variable {L : T → Lin V}

def protectedRow (R : Lin V) (F : Finset V) (v : V) :=
  if G.degree v ≤ 2 then 1 else keep G R F v

def protectedSum (R : Lin V) (F : Finset V) := ∑ v, protectedRow G R F v
def protectedPrice (d : ℕ) := if d ≤ 2 then 1 else unforced d

omit [Fintype V] in
theorem row_unit {H : Net V} (h : coupled R H) (F : Finset V) (v : V) :
    score G R F v ≤ 1 := by
  have ha : due 0 0 = 1 := by norm_num [due,Pri.Arith.B,B0,digit,S]
  have hb : due 1 0 = I := by norm_num [due,Pri.Arith.B,B1,digit,S,I]
  have h1 (X : Finset V) : entry G v (F ∪ X) ≤ 1 := by
    rw [entry_eq]
    by_cases hv : v ∈ F ∪ X
    · rw [ind_true _ hv,show Tree.mark (F ∪ X) v = 1 by simp [Tree.mark,hv],mul_one,alpha]
      have hc := due_mono (by decide : 1 ≤ 1) (Nat.zero_le (cnt G v (F ∪ X)))
      linarith only [hc,hb]
    · rw [ind_false _ hv,show Tree.mark (F ∪ X) v = 0 by simp [Tree.mark,hv],mul_zero,zero_add]
      exact (due_mono (by decide : 0 ≤ 1) (Nat.zero_le _)).trans_eq ha
  refine (h.1.mono (g := fun _ => 1) h1).trans_eq ?_
  rw [const,h.mass_one,one_mul]

theorem protected_pressure {u : V} (hr : coupled R ∅) (hu : u ∉ F) (v : V) :
    protectedRow G R (insert u F) v - protectedRow G R F v ≤
      (if v=u then scaleP*room G F u else 0) -
      (if v ∈ near G F u then scaleP*wt (G.degree v) else 0) := by
  by_cases hd : G.degree v ≤ 2
  · have hx : v ∉ near G F u := by
      intro hv
      have := ((mem_near G).mp hv).2.2.1
      omega
    rw [protectedRow,protectedRow,ite_eq_left hd,ite_eq_left hd,sub_self,ite_eq_right hx,sub_zero]
    split
    · exact mul_nonneg scaleP_pos.le (Nat.cast_nonneg _)
    · exact le_rfl
  · rw [protectedRow,protectedRow,ite_eq_right hd,ite_eq_right hd]
    exact keep_pressure G hr hu v

theorem protected_tight (hr : coupled R ∅) (hm : ∀ X, protectedSum G R F ≤ protectedSum G R X) :
    tight G F := by
  intro u hu
  have h := sum_le_sum (s := univ) (fun v _ => protected_pressure G hr hu v)
  rw [sum_sub_distrib,sum_sub_distrib,sum_ite_eq',ite_eq_left (mem_univ u),← sum_filter,
    show univ.filter (fun v => v ∈ near G F u) = near G F u by ext; simp,← mul_sum] at h
  have h0 := hm (insert u F)
  unfold protectedSum at h0
  have hl := sub_nonneg.mp ((sub_nonneg.mpr h0).trans h)
  rw [← Nat.cast_sum] at hl
  exact Nat.cast_le.mp (le_of_mul_le_mul_left hl scaleP_pos)

theorem protected_start (hr : coupled R ∅) :
    protectedSum G R ∅ = ∑ v, protectedPrice (G.degree v) := by
  unfold protectedSum
  apply sum_congr rfl
  intro v _
  by_cases hv : G.degree v ≤ 2
  · simp [protectedPrice,protectedRow,hv]
  rw [protectedPrice,protectedRow,ite_eq_right hv,ite_eq_right hv,keep,direct G hr (by simp [calm])]
  simp [live,calm,unforced]

theorem protected_best (hr : coupled R ∅) :
    ∃ F, tight G F ∧ protectedSum G R F ≤ ∑ v, protectedPrice (G.degree v) := by
  obtain ⟨F,_,hf⟩ := exists_min_image univ (protectedSum G R) univ_nonempty
  exact ⟨F,protected_tight G hr (fun X => hf X (mem_univ _)),(hf ∅ (mem_univ _)).trans_eq (protected_start G hr)⟩

theorem Mixture.protected_mean (h : Mixture G F B D) (hr : coupled R ∅) (ht : tight G F)
    (hl : ∀ i ∈ B.s, coupled (L i) (D i)) (x : V) :
    B.av (fun i => score G (L i) F x) ≤ protectedRow G R F x + prob (leanExtra G F x) := by
  by_cases hd : G.degree x ≤ 2
  · have hl' : B.av (fun i => score G (L i) F x) ≤ B.av (fun _ => 1) :=
      B.le fun i hi => row_unit G (hl i hi) F x
    rw [B.const] at hl'
    rw [protectedRow,ite_eq_left hd]
    exact hl'.trans (le_add_of_nonneg_right (by unfold prob; positivity))
  · rw [protectedRow,ite_eq_right hd]
    exact h.cheaper_score G hr ht hl (by omega)

theorem Mixture.universal_mean (h : Mixture G F B D) (hr : coupled R ∅) (ht : tight G F) :
    (gamma G:ℝ) ≤ protectedSum G R F + ∑ x, prob (leanExtra G F x) := by
  classical
  have hx : ∀ i, ∃ L, i ∈ B.s → coupled L (D i) := by
    intro i
    by_cases hi : i ∈ B.s
    · obtain ⟨L,hl⟩ := coupled_exists (h.good i hi).1
      exact ⟨L,fun _ => hl⟩
    · exact ⟨R,fun hh => False.elim (hi hh)⟩
  choose L hl using hx
  have h1 : B.av (fun _ => (gamma G:ℝ)) ≤ B.av (fun i => ∑ x, score G (L i) F x) :=
    B.le fun i hi => score_bound G (hl i hi).1 (hl i hi).mass_one F
  rw [B.const,B.sum _ (fun x i => score G (L i) F x)] at h1
  rw [protectedSum,← sum_add_distrib]
  exact h1.trans (sum_le_sum fun x _ => h.protected_mean G hr ht hl x)

theorem universal_pairs (round : Rounding) :
    (P:ℝ) * gamma G ≤ (P:ℝ) * ∑ v, protectedPrice (G.degree v) + 21163 * mult G := by
  have he : chain (∅ : Net V) := by simp [chain,simple,degree,ports]
  obtain ⟨R,hr⟩ := coupled_exists he
  obtain ⟨F,ht,hf⟩ := protected_best G hr
  obtain ⟨T,B,D,h⟩ := mixture G round ht
  have h0 := mul_le_mul_of_nonneg_left (h.universal_mean G hr ht) Ppos.le
  rw [mul_add] at h0
  exact h0.trans (add_le_add (mul_le_mul_of_nonneg_left hf Ppos.le) (leanExtra_total G ht))

#print axioms universal_pairs
end
end WoW389.Lottery
