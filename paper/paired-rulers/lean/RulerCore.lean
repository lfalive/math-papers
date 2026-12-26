import RulerLimit
import RulerJoint
open Finset
open scoped Classical
noncomputable section
namespace JointGrid.Rulers

variable {family : Type} [RulerLists family]

def pairRest (S : Finset ℕ) (a b : ℕ) := (S.erase a).erase b
variable {r a b x y : ℕ} {S T : Finset ℕ} {f : ℕ → ℕ}

lemma critical_cap (hc : Critical r S) (ha : a ∈ S) :
    (choices a).card ≤ expense (touch r (S.erase a) a).card := by
  obtain ⟨f,hf⟩ := hc.2 _ (erase_ssubset ha)
  have he : residual r (S.erase a) f a = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x hx
    have ht := (place_iff hf (notMem_erase _ _)).mp hx
    rw [insert_erase ha] at ht
    exact hc.1 ⟨_,ht⟩
  have h := residual_budget r a (S.erase a) f
  rwa [he,card_empty,zero_add] at h

lemma pair_fits (hf : Fits r f T) (ha : a ∉ T) (hb : b ∉ T) (hab : a ≠ b)
    (hx : x ∈ residual r T f a) (hy : y ∈ residual r T f b) :
    Fits r (put (put f b y) a x) (insert a (insert b T)) ↔ miss (joint r T f a b) x y := by
  have h : a ∉ insert b T := by simp [hab,ha]
  exact (place_iff ((place_iff hf hb).mp hy) h).symm.trans (coexist hb hx hy)

theorem critical_cover (hc : Critical r S) (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b)
    (hf : Fits r f (pairRest S a b)) :
    let T := pairRest S a b
    let A := residual r T f a
    let B := residual r T f b
    0 < A.card → 0 < B.card → Bottleneck (cuts (joint r T f a b) A B) A B := by
  intro T A B hx hy
  apply cover_grid joint_proper hx hy
  intro x h1 y h2 h3
  have hna : a ∉ T := by simp [T,pairRest]
  have hnb : b ∉ T := notMem_erase _ _
  have hh := (pair_fits hf hna hnb hab h1 h2).mpr h3
  have h4 : insert a (insert b (pairRest S a b)) = S := by
    rw [pairRest,insert_erase (mem_erase.mpr ⟨hab.symm,hb⟩),insert_erase ha]
  rw [h4] at hh
  exact hc.1 ⟨_,hh⟩

lemma pair_works (hc : Critical r S) (ha : a ∈ S) (b : ℕ) :
    Works r (pairRest S a b) :=
  hc.2 _ (Finset.ssubset_of_subset_of_ssubset (erase_subset _ _) (erase_ssubset ha))

def limited (r : ℕ) (T : Finset ℕ) (a b : ℕ) :=
  let m := (touch r T a).card
  let n := (touch r T b).card
  let c := (common r T a b).card
  expense m < (choices a).card → expense n < (choices b).card →
    (choices a).card+(choices b).card ≤ expense m + expense n + cost c + 2

theorem critical_pair (hc : Critical r S) (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) :
    limited r (pairRest S a b) a b := by
  let T := pairRest S a b
  obtain ⟨f,hf⟩ := pair_works hc ha b
  have h1 := residual_budget r a T f
  have h2 := residual_budget r b T f
  unfold T at h1 h2
  intro h3 h4
  have h5 := critical_cover hc ha hb hab hf (by omega) (by omega)
  have h6 := h5.total
  have h7 := (card_filter_le (joint r T f a b) (fun e => ∃ x ∈ residual r T f a,
    ∃ y ∈ residual r T f b, e.1*(x:ℤ)+e.2.1*(y:ℤ)=e.2.2)).trans (joint_bound r a b T f)
  unfold T at h7
  unfold cuts at h6
  omega

#print axioms critical_cap
#print axioms pair_fits
#print axioms critical_cover
#print axioms critical_pair
end JointGrid.Rulers
