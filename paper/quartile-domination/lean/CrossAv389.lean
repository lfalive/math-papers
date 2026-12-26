import PairSplit389

/-! Joint law of two row counts after exposing the labels of both endpoints. -/
open Finset SimpleGraph
namespace WoW389.Anchor.Mates
noncomputable section
open Lottery
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
variable (M : Mates G)

theorem four_free (A B C D : Finset V)
    (ha : M.clean A) (hb : M.clean B) (hc : M.clean C) (hd : M.clean D)
    (ab : M.remote A B) (ac : M.remote A C) (ad : M.remote A D)
    (bc : M.remote B C) (bd : M.remote B D) (cd : M.remote C D)
    (f : ℕ → ℕ → ℕ → ℕ → ℝ) :
    M.draw.av (fun X => f (Lottery.hits A X) (Lottery.hits B X)
      (Lottery.hits C X) (Lottery.hits D X)) =
    half A.card (fun i => half B.card (fun j => half C.card (fun k =>
      half D.card (fun h => f i j k h)))) := by
  rw [M.av_hits A ha (fun i X => f i (Lottery.hits B X) (Lottery.hits C X) (Lottery.hits D X))
    (fun _ x hx X => by rw [M.remote_hits ab x hx X,M.remote_hits ac x hx X,M.remote_hits ad x hx X])]
  congr 1; funext i
  rw [M.av_hits B hb (fun j X => f i j (Lottery.hits C X) (Lottery.hits D X))
    (fun _ x hx X => by rw [M.remote_hits bc x hx X,M.remote_hits bd x hx X])]
  congr 1; funext j
  rw [M.av_hits C hc (fun k X => f i j k (Lottery.hits D X))
    (fun _ x hx X => by rw [M.remote_hits cd x hx X])]
  congr 1; funext k
  rw [M.av_hits D hd (fun h _ => f i j k h) (by intros; rfl)]
  simp_rw [M.draw.const]

theorem two_free {A B : Finset V} (ha : M.clean A) (hb : M.clean B)
    (f : ℕ → ℕ → ℝ) :
    M.draw.av (fun X => f (Lottery.hits A X) (Lottery.hits B X)) =
    half (A ∩ B).card (fun i => half (M.opposite A B).card (fun j =>
      half (M.minus A B).card (fun k => half (M.minus B A).card (fun h =>
        f (i+j+k) (i+((M.opposite A B).card-j)+h))))) := by
  let W := M.opposite A B
  let U := M.minus A B
  let D := M.minus B A
  have he : M.remote (A ∩ B) U :=
    M.remote_symm (M.remote_sub (M.minus_remote A B) (Subset.refl _) inter_subset_right)
  have hf : M.remote (A ∩ B) D :=
    M.remote_symm (M.remote_sub (M.minus_remote B A) (Subset.refl _) inter_subset_left)
  have hg : M.remote U D := M.remote_sub (M.minus_remote A B) (Subset.refl _) (M.minus_sub _ _)
  have h := M.four_free (A ∩ B) W U D (M.clean_sub ha inter_subset_left)
    (M.clean_sub ha (M.opp_sub _ _)) (M.clean_sub ha (M.minus_sub _ _))
    (M.clean_sub hb (M.minus_sub _ _)) (M.shared_remote ha hb) he hf (M.opp_remote ha)
    (M.opp_remote_rev _ _) hg (fun i j k h => f (i+j+k) (i+(W.card-j)+h))
  apply Eq.trans _ h
  apply M.draw.eq
  intro X hX
  rw [M.split_hits A hb,M.split_hits B ha,M.opposite_hits A B (M.mem_pop.mp hX),inter_comm B A]

theorem two_bound {A B : Finset V} (ha : M.clean A) (hb : M.clean B)
    {d q t e r u : ℕ} (hd : 3 ≤ d) (hde : d ≤ e) (he : e ≤ 11)
    (hq : ok d q t) (hr : ok e r u) (ht : t=0 ↔ u=0)
    (hA : A.card = rem d q t) (hB : B.card = rem e r u) :
    M.draw.av (fun X => averaged t u (q+Lottery.hits A X) (r+Lottery.hits B X)) ≤
      (allowance d q t:ℝ) + allowance e r u := by
  have eA := M.split_card A hb
  have eB := M.split_card B ha
  rw [inter_comm B A,M.opp_card B A] at eB
  let x := (A ∩ B).card
  let y := (M.opposite A B).card
  have h0 := joint_bound (x:=x) (y:=y) hd hde he hq hr ht
    (by unfold x y; omega) (by unfold x y; omega)
  rw [M.two_free ha hb (fun i j => averaged t u (q+i) (r+j))]
  unfold jointMean x y at h0
  dsimp only at h0
  rw [show rem d q t - (A∩B).card - (M.opposite A B).card = (M.minus A B).card by omega,
    show rem e r u - (A∩B).card - (M.opposite A B).card = (M.minus B A).card by omega] at h0
  simpa only [Nat.add_assoc] using h0

#print axioms two_bound
end
end WoW389.Anchor.Mates
