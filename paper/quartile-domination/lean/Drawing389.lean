import Plan389
import RoundedSlots389

/-! Supported integer flows as auxiliary graphs. -/
open Finset SimpleGraph
namespace WoW389.Lottery
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]

def ind (H : Net V) (x y : V) : ℝ := if (x,y) ∈ H then 1 else 0

omit [Fintype V] in
theorem ind_sum (H : Net V) (A : Finset V) :
    (count H A:ℝ) = ∑ x ∈ A, ∑ y ∈ A, ind H x y := by
  have e : arcs H A = A ×ˢ A ∩ H := by
    ext a
    simp [arcs,and_comm]
  rw [count,e,← Finset.sum_product' (f := fun x y => ind H x y)]
  simp [ind]

def edgesOf (M : V → V → ℝ) : Net V := by
  classical
  exact univ.filter fun e => M e.1 e.2 = 1

omit [DecidableEq V] in
theorem mem_edgesOf {M : V → V → ℝ} {x y : V} : (x,y) ∈ edgesOf M ↔ M x y = 1 := by
  simp [edgesOf]

theorem ind_edgesOf {A M : V → V → ℝ} (h : Balanced A M) : ind (edgesOf M) = M := by
  funext x y
  simp only [ind,mem_edgesOf]
  rcases h.integral x y with e|e <;> simp [e]

variable (G : SimpleGraph V) [DecidableRel G.Adj]
variable {F : Finset V} {M : V → V → ℝ} {H : Net V} {x : V}

def valid (F : Finset V) (H : Net V) := ∀ e ∈ H, allowed G F e.1 e.2

omit [DecidableEq V] in
theorem valid.simple (h : valid G F H) : simple H := by
  intro e he hm
  exact (h e he).2.2.2.1 (h _ hm).2.1

theorem valid.row_real (h : valid G F H) (hx : live G F x) :
    (degree H x:ℝ) = row (ind H) x := by
  rw [← card_nbr (h.simple G)]
  have e : nbr H x = univ.filter fun y => (x,y) ∈ H := by
    ext y
    have hz : (y,x) ∉ H := fun he => (h _ he).2.2.2.1 hx
    simp [mem_nbr,hz]
  simp [e,row,ind]

theorem valid.col_real (h : valid G F H) (hx : ¬live G F x) :
    (degree H x:ℝ) = col (ind H) x := by
  rw [← card_nbr (h.simple G)]
  have e : nbr H x = univ.filter fun y => (y,x) ∈ H := by
    ext y
    have hz : (x,y) ∉ H := fun he => hx (h _ he).2.1
    simp [mem_nbr,hz]
  simp [e,col,ind]

theorem realized (h : Balanced (plan G F) (ind H)) : usable G F H := by
  have hv : valid G F H := by
    rintro ⟨x,y⟩ he
    by_contra hn
    have hz := h.off x y (plan_off G hn)
    simp [ind,he] at hz
  refine ⟨⟨hv.simple G,?_⟩,hv⟩
  intro x
  suffices hq : (degree H x:ℝ) ≤ 2 by exact_mod_cast hq
  by_cases hx : live G F x
  · rw [hv.row_real G hx]; exact h.rows x
  · rw [hv.col_real G hx]; exact h.cols x


variable {T : Type} {B : Pool T} {D : T → Net V}

structure Mixture (F : Finset V) (B : Pool T) (D : T → Net V) : Prop where
  good : ∀ i ∈ B.s, usable G F (D i)
  marg : ∀ x y, B.av (fun i => ind (D i) x y) = plan G F x y
  low : ∀ i ∈ B.s, ∀ x, live G F x → target G F x ≤ P → degree (D i) x ≤ 1
  high : ∀ i ∈ B.s, ∀ x, live G F x → P ≤ target G F x → 1 ≤ degree (D i) x

theorem Mixture.mean_degree (h : Mixture G F B D) (hx : live G F x) :
    B.av (fun i => (degree (D i) x:ℝ)) = prob (target G F x) := by
  have hv : ∀ i ∈ B.s, valid G F (D i) := fun i hi => (h.good i hi).2
  rw [← row_plan]
  refine (B.eq (g := fun i => row (ind (D i)) x)
    (fun i hi => (hv i hi).row_real G hx)).trans ?_
  unfold row
  rw [B.sum _ (fun y i => ind (D i) x y)]
  simp_rw [h.marg]

theorem Mixture.mean_count (h : Mixture G F B D) (A : Finset V) :
    B.av (fun i => (count (D i) A:ℝ)) = ∑ x ∈ A, ∑ y ∈ A, plan G F x y := by
  simp_rw [ind_sum]
  rw [B.sum _ (fun x i => ∑ y ∈ A, ind (D i) x y)]
  refine sum_congr rfl ?_
  intro x _
  rw [B.sum _ (fun y i => ind (D i) x y)]
  simp_rw [h.marg]

theorem mixture (round : Rounding) (ht : tight G F) :
    ∃ (T : Type) (B : Pool T) (D : T → Net V), Mixture G F B D := by
  obtain ⟨T,B,M,h,hm⟩ := balance round (fractional G ht)
  let D := fun i => edgesOf (M i)
  have g : ∀ i ∈ B.s, Balanced (plan G F) (ind (D i)) := by
    intro i hi
    rw [ind_edgesOf (h i hi)]
    exact h i hi
  have hu : ∀ i ∈ B.s, usable G F (D i) := fun i hi => realized G (g i hi)
  have hv : ∀ i ∈ B.s, valid G F (D i) := fun i hi => (hu i hi).2
  refine ⟨T,B,D,hu,?_,?_,?_⟩
  · intro x y
    rw [← hm]
    exact B.eq fun i hi => by rw [ind_edgesOf (h i hi)]
  · intro i hi x hx he
    have h1 : row (plan G F) x ≤ 1 := by rw [row_plan]; exact (prob_ok he).2
    have h2 := (g i hi).low x h1
    rw [← (hv i hi).row_real G hx] at h2
    exact_mod_cast h2
  · intro i hi x hx he
    have h1 : 1 ≤ row (plan G F) x := by
      rw [row_plan,prob,le_div_iff₀ Ppos,one_mul]; exact_mod_cast he
    have h2 := (g i hi).high x h1
    rw [← (hv i hi).row_real G hx] at h2
    exact_mod_cast h2

#print axioms mixture
#print axioms Mixture.mean_degree
#print axioms Mixture.mean_count
end
end WoW389.Lottery
