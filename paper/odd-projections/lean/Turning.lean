import BareHit
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Lattice
namespace StackWindows
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


abbrev Plane := ℝ × ℝ

def read (a b : ℝ) (q : Plane) := a*q.1+b*q.2

def path (p : Plane) (t : ℝ) : ℝ := read (2*t-1) (t*(1-t)) p

lemma path_cont (p : Plane) : Continuous (path p) := by
  unfold path read
  exact (((continuous_const.mul continuous_id').sub continuous_const).mul continuous_const).add
    ((continuous_id'.mul (continuous_const.sub continuous_id')).mul continuous_const)

theorem turn (P : Finset Plane) (hp : P.Nonempty) {d c : ℝ} (hc : 0 < c) (hd : c < d) :
    ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ ∃ lo hi : ℝ,
      let A := P.image (read a b)
      lo ∈ A ∧ hi ∈ A ∧ (∀ x ∈ A, lo ≤ x ∧ x ≤ hi) ∧ hi-((hi-lo)/d)*c ∈ A := by
  obtain ⟨p,hp',hx⟩ := exists_max_image P Prod.fst hp
  let L (t : ℝ) := P.inf' hp (fun q => path q t)
  let U (t : ℝ) := P.sup' hp (fun q => path q t)
  have cl : Continuous L := Continuous.finset_inf'_apply (f:=path) hp (fun q _ => path_cont q)
  have cu : Continuous U := Continuous.finset_sup'_apply (f:=path) hp (fun q _ => path_cont q)
  let f (t : ℝ) := d*(path p t-U t)+(U t-L t)*c
  have cf : Continuous f := (continuous_const.mul ((path_cont p).sub cu)).add
    ((cu.sub cl).mul continuous_const)
  have le (t : ℝ) (q : Plane) (hq : q ∈ P) : L t ≤ path q t ∧ path q t ≤ U t :=
    ⟨inf'_le (fun q => path q t) hq,le_sup' (fun q => path q t) hq⟩
  have h0 : path p 0 = L 0 := by
    apply le_antisymm _ (le 0 _ hp').1
    apply le_inf'
    intro q hq
    simpa [path,read] using hx _ hq
  have h1 : path p 1 = U 1 := by
    apply le_antisymm (le 1 _ hp').2
    apply sup'_le
    intro q hq
    simpa [path,read] using hx _ hq
  have hf0 : f 0 ≤ 0 := by
    have h := (le 0 _ hp').2
    rw [h0] at h
    dsimp only [f]
    rw [h0]
    nlinarith
  have hf1 : 0 ≤ f 1 := by
    have h := (le 1 _ hp').1
    rw [h1] at h
    dsimp only [f]
    rw [h1,sub_self,mul_zero,zero_add]
    exact mul_nonneg (sub_nonneg.mpr h) hc.le
  obtain ⟨t,_,he⟩ := intermediate_value_Icc zero_le_one cf.continuousOn ⟨hf0,hf1⟩
  refine ⟨2*t-1,t*(1-t),?_,L t,U t,?_,?_,?_,?_⟩
  · by_cases ht : 2*t-1=0
    · exact .inr (mul_ne_zero (by linarith) (by linarith))
    exact .inl ht
  · obtain ⟨x,hx,heq⟩ := exists_mem_eq_inf' hp (fun q => path q t)
    exact mem_image.mpr ⟨x,hx,heq.symm⟩
  · obtain ⟨x,hx,heq⟩ := exists_mem_eq_sup' hp (fun q => path q t)
    exact mem_image.mpr ⟨x,hx,heq.symm⟩
  · intro x h
    obtain ⟨q,hq,rfl⟩ := mem_image.mp h
    exact le _ _ hq
  refine mem_image.mpr ⟨p,hp',?_⟩
  change path p t = U t-(U t-L t)/d*c
  have hne := (hc.trans hd).ne'
  have hmul : (U t-L t)/d*d=U t-L t := div_mul_cancel₀ _ hne
  dsimp only [f] at he
  apply mul_left_cancel₀ hne
  nlinarith only [he,congrArg (fun x => x*c) hmul]

#print axioms turn
end
end StackWindows
