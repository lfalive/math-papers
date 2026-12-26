import BlockSize
import BalancedCore

/-! The exact optimal block size and the simultaneous finite tests. -/
namespace JointGrid.Multi
open Finset JointGrid.Rulers
open scoped Classical
noncomputable section

def bestOld (m : ℕ) : ℕ := 2*m/3

def fee (m c : ℕ) := budget (m-c) c

private theorem unit_step {m c : ℕ} (hc : c < m) :
    2 * fee m c + 9*(c+1)^2 + 2 =
    2 * fee m (c+1) + 6*m*(c+1) + 3*(c+1) := by
  let k := m-(c+1)
  have h0 := balance (m-c) c
  have h1 := balance k (c+1)
  change 2 * budget (m-c) c + _ + _ = 2 * budget k (c+1) + _ + _
  rw [show c+(m-c)=m by omega,show m-c=k+1 by omega] at h0
  rw [show c+1+k=m by omega] at h1
  rw [show m-c=k+1 by omega,show m=c+1+k by omega]
  unfold cost at h0 h1
  linarith only [h0,h1]

private theorem before {m c : ℕ} (h : c < bestOld m) : fee m (c+1) < fee m c := by
  unfold bestOld at h
  have hp := Nat.mul_le_mul_right (3*(c+1)) (show 3*(c+1) ≤ 2*m by omega)
  nlinarith [unit_step (show c < m by omega)]

private theorem after {m c : ℕ} (h : bestOld m ≤ c) (hc : c < m) :
    fee m c < fee m (c+1) := by
  unfold bestOld at h
  have hp := Nat.mul_le_mul_right (3*(c+1)) (show 2*m+1 ≤ 3*(c+1) by omega)
  nlinarith [unit_step hc]

private theorem lower {m c : ℕ} (h : c < bestOld m) : fee m (bestOld m) < fee m c := by
  by_cases h0 : c+1=bestOld m
  · rw [← h0]
    exact before h
  exact lt_trans (lower (show c+1 < bestOld m by omega)) (before h)
termination_by bestOld m - c

private theorem upper {m c : ℕ} (h : bestOld m < c) (hc : c ≤ m) :
    fee m (bestOld m) < fee m c := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show c ≠ 0 by omega)
  by_cases h0 : d=bestOld m
  · subst d
    exact after le_rfl hc
  exact lt_trans (upper (show bestOld m < d by omega) (by omega)) (after (by omega) hc)
termination_by c

theorem unique_best {m c : ℕ} (hc : c ≤ m) (hne : c ≠ bestOld m) :
    fee m (bestOld m) < fee m c := by
  rcases lt_or_gt_of_ne hne with l|l
  · exact lower l
  exact upper l hc

variable {family : Type} [RulerLists family] {r : ℕ}

theorem finite_opt {S : Finset ℕ} {m : ℕ} (hs : S.card=m+1)
    (hb : ∀ i ∈ S, fee m (bestOld m) < (choices i).card) : Works r S := by
  apply uniform (h:=m-bestOld m) (c:=bestOld m) r _ hb
  unfold bestOld
  omega

theorem together {P : ℕ → Prop} :
    Global r P ↔ ∀ S : Finset ℕ, InRange r P S → S.Nonempty →
      Rulers.Thin r S → Thin r S → Ranked S → Works r S := by
  constructor
  · exact fun h S hs _ _ _ _ => finite_criterion.mp h S hs
  intro h
  by_contra hh
  obtain ⟨S,hn,hs,ht,hc⟩ := thin_core.mp hh
  have he := critical_thin hc
  exact hc.1 (h S hs hn ht he (quantile he))

#print axioms unique_best
#print axioms finite_opt
#print axioms together
end
end JointGrid.Multi
