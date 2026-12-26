import Pool389
import AnchorEdge389

/-! Independent orientations of the edges of a perfect matching. -/
open Finset SimpleGraph
namespace WoW389.Anchor
noncomputable section
open Lottery WoW389.Tree

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

structure Mates (G : SimpleGraph V) where
  p : V → V
  back : ∀ x, p (p x) = x
  adj : ∀ x, G.Adj x (p x)
  seed : Finset V
  valid : ∀ x, p x ∈ seed ↔ x ∉ seed

namespace Mates
variable (M : Mates G)

omit [Fintype V] [DecidableEq V] in
theorem inj : Function.Injective M.p := Function.Involutive.injective M.back

omit [Fintype V] [DecidableEq V] in
theorem other (x : V) : x ≠ M.p x := (M.adj x).ne

def trial (X : Finset V) := ∀ x, M.p x ∈ X ↔ x ∉ X
instance (X : Finset V) : Decidable (M.trial X) := by unfold trial; infer_instance

def pop := univ.filter M.trial

theorem mem_pop {X : Finset V} : X ∈ M.pop ↔ M.trial X := by simp [pop]

theorem has_seed : 0 < (M.pop.card:ℝ) := by
  exact_mod_cast (card_pos.mpr (show M.pop.Nonempty from ⟨M.seed,M.mem_pop.mpr M.valid⟩))

def draw : Pool (Finset V) where
  s := M.pop
  w _ := 1/M.pop.card
  pos _ _ := one_div_pos.mpr M.has_seed
  total := by rw [sum_const,nsmul_eq_mul,mul_one_div,div_self M.has_seed.ne']

def swap (x : V) (X : Finset V) := X.image (Equiv.swap x (M.p x))

omit [Fintype V] in
theorem mem_swap {x y : V} {X : Finset V} :
    y ∈ M.swap x X ↔ Equiv.swap x (M.p x) y ∈ X := by
  constructor
  · intro h
    obtain ⟨a,ha,rfl⟩ := mem_image.mp h
    simpa using ha
  · intro h
    exact mem_image.mpr ⟨_,h,by simp⟩

omit [Fintype V] in
theorem swap_back (x : V) : Function.Involutive (M.swap x) := by
  intro X
  ext y
  simp only [M.mem_swap,Equiv.swap_apply_self]

omit [Fintype V] in
theorem swap_trial (x : V) {X : Finset V} (h : M.trial X) : M.trial (M.swap x X) := by
  intro y
  rw [M.mem_swap,M.mem_swap]
  by_cases hy : y=x
  · subst y
    simp [h x]
  by_cases hz : y=M.p x
  · subst y
    simp [M.back,h x]
  have he : M.p y ≠ x := fun e => hz (by rw [← e,M.back])
  rw [Equiv.swap_apply_of_ne_of_ne he (M.inj.ne hy),Equiv.swap_apply_of_ne_of_ne hy hz]
  exact h y

theorem av_swap (x : V) (f : Finset V → ℝ) :
    M.draw.av (fun X => f (M.swap x X)) = M.draw.av f := by
  have hm : ∀ X ∈ M.pop, M.swap x X ∈ M.pop :=
    fun _ h => M.mem_pop.mpr (M.swap_trial x (M.mem_pop.mp h))
  exact sum_nbij' (M.swap x) (M.swap x) hm hm
    (fun X _ => M.swap_back x X) (fun X _ => M.swap_back x X) (fun _ _ => rfl)

theorem average (x : V) (f : Finset V → ℝ) :
    M.draw.av f = M.draw.av (fun X => (1/2)*(f X + f (M.swap x X))) := by
  rw [M.draw.scale,M.draw.add,M.av_swap]
  ring

omit [Fintype V] in
theorem flip_bit (x : V) {X : Finset V} (h : M.trial X) :
    mark (M.swap x X) x = 1 - mark X x := by
  by_cases hx : x ∈ X <;> simp [mark,M.mem_swap,h x,hx]

omit [Fintype V] in
theorem flip_same {x y : V} {X : Finset V} (hx : y ≠ x) (hy : y ≠ M.p x) :
    y ∈ M.swap x X ↔ y ∈ X := by rw [M.mem_swap,Equiv.swap_apply_of_ne_of_ne hx hy]

omit [Fintype V] in
theorem fixed_hits {x : V} {A : Finset V} (hx : x ∉ A) (hy : M.p x ∉ A) (X : Finset V) :
    Lottery.hits A (M.swap x X) = Lottery.hits A X := by
  have h : A ∩ M.swap x X = A ∩ X := by
    ext y
    by_cases h : y ∈ A
    · have e := M.flip_same (X:=X) (show y ≠ x by grind) (show y ≠ M.p x by grind)
      simp [h,e]
    simp [h]
  exact congrArg Finset.card h

end Mates
end
end WoW389.Anchor
