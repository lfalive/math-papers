import Account389
import Expect389
import LocalNet389

/-! The forced and coupled construction, averaged over every supported auxiliary graph. -/
open Finset SimpleGraph
namespace WoW389.Lottery
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {F : Finset V} {R : Lin V} {x : V} {T : Type} {B : Pool T} {D : T → Net V}
variable {L : T → Lin V}

theorem Mixture.mean_active (h : Mixture G F B D) (hr : coupled R ∅) (ht : tight G F)
    (hl : ∀ i ∈ B.s, coupled (L i) (D i)) (hx : live G F x) :
    B.av (fun i => score G (L i) F x) ≤ keep G R F x + prob (extra G F x) := by
  have h1 : B.av (fun i => score G (L i) F x) ≤
      B.av (fun i => value p (G.degree x) - gain (G.degree x) (degree (D i) x) +
        DP.rate (G.degree x) * count (D i) (G.neighborFinset x)) :=
    B.le fun i hi => active_cost G (h.good i hi) (hl i hi) hx
      (fun hd he => h.high i hi _ hx ((target_ok G ht hx).1 hd he))
  rw [B.add,B.sub,B.const,B.scale] at h1
  have h2 := h.mean_overhead G ht hx
  have h3 := h.mean_gain G ht hx
  simp only [keep,extra,hx,↓reduceIte,direct G hr hx.1,prob,Nat.cast_add,add_div]
  unfold prob at h2 h3
  linarith only [h1,h2,h3]

theorem Mixture.mean_score (h : Mixture G F B D) (hr : coupled R ∅) (ht : tight G F)
    (hl : ∀ i ∈ B.s, coupled (L i) (D i)) (hm : 3 ≤ G.degree x) :
    B.av (fun i => score G (L i) F x) ≤ keep G R F x + prob (extra G F x) := by
  by_cases hx : live G F x
  · exact h.mean_active G hr ht hl hx
  have h1 : B.av (fun i => score G (L i) F x) ≤ B.av (fun _ => score G R F x) :=
    B.le fun i hi => inactive G hr (h.good i hi) (hl i hi) x hm hx
  rw [B.const] at h1
  simp only [keep,hx,↓reduceIte,sub_zero]
  exact h1.trans (le_add_of_nonneg_right (by unfold prob; positivity))

theorem Mixture.mean_total (h : Mixture G F B D) (hr : coupled R ∅) (ht : tight G F)
    (hm : ∀ x, 3 ≤ G.degree x) :
    (gamma G:ℝ) ≤ potential G R F + ∑ x, prob (extra G F x) := by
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
  rw [potential,← sum_add_distrib]
  exact h1.trans (sum_le_sum fun x _ => h.mean_score G hr ht hl (hm x))

theorem pairs_bound (round : Rounding) (hm : ∀ x, 3 ≤ G.degree x) :
    (P:ℝ) * gamma G ≤ (P:ℝ) * ∑ v, unforced (G.degree v) + 22532 * mult G := by
  have he : chain (∅ : Net V) := by simp [chain,simple,degree,ports]
  obtain ⟨R,hr⟩ := coupled_exists he
  obtain ⟨F,ht,hf⟩ := best G hr
  obtain ⟨T,B,D,h⟩ := mixture G round ht
  have h0 := mul_le_mul_of_nonneg_left (h.mean_total G hr ht hm) Ppos.le
  rw [mul_add] at h0
  exact h0.trans (add_le_add (mul_le_mul_of_nonneg_left hf Ppos.le) (extra_total G ht))

#print axioms pairs_bound
end
end WoW389.Lottery
