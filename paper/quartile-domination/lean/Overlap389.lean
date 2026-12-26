import Bounds4_389

/-! Reading two-root and three-root data from a frame. -/
open Finset SimpleGraph
namespace WoW389.Probe
open Pri.Arith Shape

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def edge (x y : V) := if G.Adj x y then 1 else 0
def shared (F : Finset V) (x y : V) := ∑ v ∈ Fᶜ, edge G x v * edge G y v

omit [Fintype V] [DecidableEq V] in
theorem edge_symm (x y : V) : edge G x y = edge G y x := by simp [edge,G.adj_comm (v := x)]

omit [Fintype V] [DecidableEq V] in
theorem edge_self (x : V) : edge G x x = 0 := by simp [edge]

omit [Fintype V] [DecidableEq V] in
theorem edge_le (x y : V) : edge G x y ≤ 1 := by unfold edge; split <;> omega

namespace Frame
variable {G} {E : Frame V} {s : Shape}

theorem shared_eq (he : Ready G E) (hs : Fit G E s) (hr : 2 ≤ E.r) :
    shared G E.force (E.y 0) (E.y 1) =
      acc (fun j => edge G (E.y 0) (E.y j) * edge G (E.y 1) (E.y j)) E.r +
      acc (fun i => s.size i * (bit i 0 * bit i 1)) s.width := by
  have h1 : E.forceᶜ = E.roots ∪ E.space := by
    ext x
    simp only [space,part,mem_union,mem_compl]
    have hx := fun (h : x ∈ E.force) => Finset.disjoint_left.mp (away he) h
    tauto
  have h2 : Disjoint E.roots E.space := Finset.disjoint_left.mpr fun _ hx hy =>
    (left_over hy).2 hx
  rw [shared,h1,sum_union h2,roots,sum_image he.inj,acc_eq,acc_eq]
  refine congrArg _ ?_
  rw [grouped he hs (Subset.refl _)]
  refine sum_congr rfl fun i hi => ?_
  rw [inter_eq_right.mpr (show E.classes G i ⊆ E.space from filter_subset _ _),
    hs.size i (mem_range.mp hi),← smul_eq_mul,← sum_const]
  refine sum_congr rfl fun x hx => ?_
  rw [← (mem_filter.mp (show x ∈ E.space.filter (fun v => E.tag G v=i) from hx)).2,
    tag_bit he _ _ (by omega),tag_bit he _ _ (by omega),edge_symm G _ x,edge_symm G (E.y 1) x]
  rfl

omit [Fintype V] [DecidableEq V] in
theorem tag_two {x : V} (hr : E.r=2) :
    E.tag G x = edge G x (E.y 0) + 2*edge G x (E.y 1) := by
  simp [tag,flag,hr,edge]

omit [Fintype V] [DecidableEq V] in
theorem tag_three {x : V} (hr : E.r=3) :
    E.tag G x = edge G x (E.y 0) + 2*edge G x (E.y 1) + 4*edge G x (E.y 2) := by
  simp [tag,flag,hr,edge]

omit [Fintype V] [DecidableEq V] in
theorem tag_none {x : V} (hr : E.r=0) : E.tag G x = 0 := by simp [tag,flag,hr]

theorem least2 {e p : ℕ} (he : e≤1) (hp : p≤1) :
    pop 2 (e+2*p) = e+p := by norm_num [pop,acc,bit]; omega

theorem least3 {e p q : ℕ} (he : e≤1) (hp : p≤1) (hq : q≤1) :
    pop 3 (e+2*p+4*q) = e+p+q := by norm_num [pop,acc,bit]; omega

theorem roots_two (he : Ready G E) (hr : E.r=2) :
    let x := E.y 0
    let y := E.y 1
    let e := edge G x y
    let w := shared G E.force x y
    let u := cnt G x E.force
    let v := cnt G y E.force
    let a := (low G).card
    let n := Fintype.card V
    let f := (E.tiles G).size
    w = f 3 ∧ u+e+f 1+f 3=4 ∧ v+e+f 2+f 3=4 ∧
      f 0+f 1+f 2+f 3+2+min a 2=n := by
  have hs := E.tiles_fit G
  have hr' : (E.tiles G).r = 2 := hr
  have hw : (E.tiles G).width = 4 := by rw [width,hr']; rfl
  have h1 := root_degree he hs 0 (by omega)
  have h2 := root_degree he hs 1 (by omega)
  have h3 := space_eq he hs
  have h4 := shared_eq he hs (by omega)
  rw [hs.rt 0 (by omega),tag_two hr,edge_self,hr',hw] at h1
  rw [hs.rt 1 (by omega),tag_two hr,edge_self,edge_symm G (E.y 1) _,hr',hw] at h2
  rw [hr',hw,forced,hs.a,hs.n] at h3
  rw [hr,hw] at h4
  dsimp only
  have he' := edge_le G (E.y 0) (E.y 1)
  rw [least2 (e := 0) (by decide) he'] at h1
  rw [least2 (p := 0) he' (by decide)] at h2
  norm_num [acc,bit,rootD,edge_self] at h1 h2 h3 h4
  exact ⟨h4,by linarith only [h1],by linarith only [h2],by linarith only [h3]⟩

theorem roots_three (he : Ready G E) (hr : E.r=3)
    (hu : cnt G (E.y 0) E.force = 0) (hv : cnt G (E.y 1) E.force = 0) :
    let x := E.y 0
    let y := E.y 1
    let z := E.y 2
    let e := edge G x y
    let p := edge G x z
    let q := edge G y z
    let w := shared G E.force x y
    let h := cnt G z E.force
    let a := (low G).card
    let n := Fintype.card V
    let f := (E.tiles G).size
    w = f 3+f 7+p*q ∧ e+p+f 1+f 3+f 5+f 7=4 ∧ e+q+f 2+f 3+f 6+f 7=4 ∧
      p+q+h+f 4+f 5+f 6+f 7=3 ∧
      f 0+f 1+f 2+f 3+f 4+f 5+f 6+f 7+3+min a 2=n := by
  have hs := E.tiles_fit G
  have hr' : (E.tiles G).r = 3 := hr
  have hw : (E.tiles G).width = 8 := by rw [width,hr']; rfl
  have h1 := root_degree he hs 0 (by omega)
  have h2 := root_degree he hs 1 (by omega)
  have h3 := root_degree he hs 2 (by omega)
  have h4 := space_eq he hs
  have h5 := shared_eq he hs (by omega)
  rw [hu,hs.rt 0 (by omega),tag_three hr,edge_self,hr',hw] at h1
  rw [hv,hs.rt 1 (by omega),tag_three hr,edge_self,edge_symm G (E.y 1) (E.y 0),hr',hw] at h2
  rw [hs.rt 2 (by omega),tag_three hr,edge_self,edge_symm G (E.y 2) (E.y 0),
    edge_symm G (E.y 2) (E.y 1),hr',hw] at h3
  rw [hr',hw,forced,hs.a,hs.n] at h4
  rw [hr,hw] at h5
  dsimp only
  have he' := edge_le G (E.y 0) (E.y 1)
  have hp := edge_le G (E.y 0) (E.y 2)
  have hq := edge_le G (E.y 1) (E.y 2)
  rw [least3 (e := 0) (by decide) he' hp] at h1
  rw [least3 (p := 0) he' (by decide) hq] at h2
  rw [least3 (q := 0) hp hq (by decide)] at h3
  norm_num [acc,bit,rootD,edge_self] at h1 h2 h3 h4 h5
  exact ⟨by linarith only [h5],by linarith only [h1],by linarith only [h2],
    by linarith only [h3],by linarith only [h4]⟩

#print axioms roots_two
#print axioms roots_three
end Frame
end WoW389.Probe
