import PairLaw389

/-! Splitting one coupled edge, and one-sided estimates after conditioning. -/
open Finset
namespace WoW389.Lottery
noncomputable section
variable {V : Type} [DecidableEq V]

def mixed (x y : V) (f : Finset V → ℝ) (X : Finset V) :=
  f X - f (X.erase x) - (f (X.erase y) - f ((X.erase x).erase y))

theorem mixed_zero {x y : V} (f : Finset V → ℝ) {X : Finset V}
    (h : x ∉ X ∨ y ∉ X) : mixed x y f X = 0 := by
  rcases h with h|h
  · simp [mixed,erase_eq_of_notMem h]
  · simp [mixed,erase_eq_of_notMem (show y ∉ X.erase x from fun e => h (mem_erase.mp e).2),erase_eq_of_notMem h]

def cross (L : Lin V) (x y : V) : Lin V :=
  L - cut L x - (cut L y - cut (cut L x) y)

theorem cross_apply (L : Lin V) (x y : V) (f : Finset V → ℝ) :
    cross L x y f = L (mixed x y f) := by
  unfold mixed
  simp only [cross,LinearMap.sub_apply,cut_apply,sub]

theorem cross_mom (L : Lin V) (x y : V) (U : Finset V) :
    mom (cross L x y) U = if x ∈ U ∧ y ∈ U then mom L U else 0 := by
  change mom L U - mom (cut L x) U - (mom (cut L y) U - mom (cut (cut L x) y) U) = _
  simp only [mom_cut]
  split_ifs <;> first | ring1 | tauto

theorem split_edge [Fintype V] {H : Net V} {x y : V} (he : (x,y) ∉ H)
    {L R : Lin V} (hl : coupled L (insert (x,y) H)) (hr : coupled R H) (f : Finset V → ℝ) :
    L f = R f - (1-rho)*R (mixed x y f) := by
  have e : L = R - (1-rho) • cross R x y := by
    apply lin_ext
    intro U
    change mom L U = mom R U - (1-rho)*mom (cross R x y) U
    rw [cross_mom,hl.2,hr.2,count_more he,pow_add]
    split <;> ring
  rw [e,← cross_apply]
  rfl

theorem split_le [Fintype V] {H : Net V} {x y : V} (he : (x,y) ∉ H)
    {L R : Lin V} (hl : coupled L (insert (x,y) H)) (hr : coupled R H) (f : Finset V → ℝ)
    (h : 0 ≤ R (mixed x y f)) : L f ≤ R f := by
  rw [split_edge he hl hr]
  exact sub_le_self _ (mul_nonneg (sub_nonneg.mpr rho_ok.2) h)

theorem tilt [Fintype V] {H : Net V} (hs : simple H) {L : Lin V} (hl : coupled L H)
    (u : V) (f : Finset V → ℝ)
    (hsame : ∀ X, f (X.erase u) = f X)
    (h : ∀ v ∈ nbr H u, ∀ X, f X ≤ f (X.erase v)) :
    p * L f ≤ L (fun X => ind (u ∈ X) * f X) := by
  obtain ⟨R,_,hm,hr⟩ := erasures (nbr H u) (fun _ => rho) (fun _ _ => rho_ok) hl.1
  have h1 : given L u f = (p • R) f := by
    apply determined (A := univ.erase u)
    · intro U hU
      have hn : u ∉ U := fun hu => notMem_erase _ _ (hU hu)
      change mom (given L u) U = p*mom R U
      rw [mom_given,hm,hl.2,hl.2,count_insert hs hn,prod_const,card_insert_of_notMem hn,
        pow_add,pow_succ p,inter_comm]
      ring
    · intro X
      have e : univ.erase u ∩ X = X.erase u := by ext; simp
      rw [e,hsame]
  rw [← given_apply,h1]
  exact mul_le_mul_of_nonneg_left (hr f h) p_ok.1.le

#print axioms split_edge
#print axioms tilt
end
end WoW389.Lottery
