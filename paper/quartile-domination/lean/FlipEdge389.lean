import FreeGeo389
import CrossAv389

/-! Exposing both orientations before taking the joint row expectation. -/
open Finset SimpleGraph
namespace WoW389.Anchor.Mates
noncomputable section
open Lottery WoW389.Tree
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
variable (M : Mates G) (x y : V)

theorem first_bit (f : ℕ → ℕ → Finset V → ℝ)
    (h : y ≠ M.p x) (hne : y ≠ x)
    (fx : ∀ i j X, f i j (M.swap x X) = f i j X)
    (fy : ∀ i j X, f i j (M.swap y X) = f i j X) :
    M.draw.av (fun X => f (mark X x) (mark X y) X) =
    M.draw.av (fun X => (f 0 1 X + f 1 0 X + (f 0 0 X + f 1 1 X))/4) := by
  have he (X : Finset V) : mark (M.swap x X) y = mark X y := by
    simp [mark,M.flip_same hne h]
  rw [M.av_bit x (fun i X => f i (mark X y) X) (fun i X => by rw [he,fx])]
  rw [M.av_bit y (fun j X => (1/2)*(f 0 j X + f 1 j X)) (fun i X => by rw [fy,fy])]
  apply M.draw.eq
  intro X _
  ring

theorem opposite_bit (f : ℕ → ℕ → Finset V → ℝ)
    (h : y = M.p x) (fx : ∀ i j X, f i j (M.swap x X) = f i j X) :
    M.draw.av (fun X => f (mark X x) (mark X y) X) =
    M.draw.av (fun X => (f 0 1 X + f 1 0 X)/2) := by
  have he : M.draw.av (fun X => f (mark X x) (mark X y) X) =
      M.draw.av (fun X => f (mark X x) (1-mark X x) X) := by
    apply M.draw.eq
    intro X hX
    by_cases hx : x ∈ X <;> simp [mark,h,M.mem_pop.mp hX x,hx]
  rw [he,M.av_bit x (fun i X => f i (1-i) X) (fun _ X => fx _ _ X)]
  apply M.draw.eq
  intro X _
  norm_num
  ring

variable [DecidableRel G.Adj]

def directional (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) (x y : V) : ℤ :=
  (mark X y:ℤ)*chi (mark X x) (nonmate G X x) (nonmate G X y)

def incident (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) (x y : V) : ℝ :=
  (directional G X x y:ℝ) + directional G X y x

def residual (X : Finset V) := M.q x + Lottery.hits (M.left x y) X

theorem pair_mean (he : G.Adj x y) :
    M.draw.av (fun X => incident G X x y) =
      M.draw.av (fun X => averaged (M.kind x y) (M.kind y x) (M.residual x y X) (M.residual y x X)) := by
  let f := fun i j X => (turn (M.kind x y) (M.kind y x)
    (M.residual x y X) (M.residual y x X) i j : ℝ)
  have hx : ∀ i j X, f i j (M.swap x X) = f i j X := by
    intro i j X
    unfold f residual
    rw [M.fixed_hits (M.left_x x y).1 (M.left_x x y).2,
      M.fixed_hits (M.left_y y x he.symm).1 (M.left_y y x he.symm).2]
  have hy : ∀ i j X, f i j (M.swap y X) = f i j X := by
    intro i j X
    unfold f residual
    rw [M.fixed_hits (M.left_y x y he).1 (M.left_y x y he).2,
      M.fixed_hits (M.left_x y x).1 (M.left_x y x).2]
  have e : M.draw.av (fun X => incident G X x y) =
      M.draw.av (fun X => f (mark X x) (mark X y) X) := by
    apply M.draw.eq
    intro X hX
    unfold incident directional f turn residual
    rw [M.left_obs x y (M.mem_pop.mp hX),M.left_obs y x (M.mem_pop.mp hX)]
    simp
  rw [e]
  by_cases hm : M.kind x y = 0
  · rw [M.opposite_bit x y f ((M.kind_zero x y).mp hm) hx]
    simp only [f,averaged,both,den,hm,↓reduceIte,add_zero,Int.cast_add,Nat.cast_ofNat]
  · rw [M.first_bit x y f (mt (M.kind_zero x y).mpr hm) he.ne.symm hx hy]
    simp only [f,averaged,both,den,hm,↓reduceIte,Int.cast_add,Nat.cast_ofNat]

theorem minor (he : G.Adj x y) (hd : 3 ≤ G.degree x) (hde : G.degree x ≤ G.degree y)
    (hf : G.degree y ≤ 11) :
    M.draw.av (fun X => incident G X x y) ≤
      (allowance (G.degree x) (M.q x) (M.kind x y):ℝ) +
       allowance (G.degree y) (M.q y) (M.kind y x) := by
  rw [M.pair_mean x y he]
  exact M.two_bound (M.left_free x y) (M.left_free y x) hd hde hf
    (M.ok_kind x y he) (M.ok_kind y x he.symm) (M.kind_symm x y) (M.left_card x y) (M.left_card y x)

#print axioms minor
end
end WoW389.Anchor.Mates
