import Forbidden
import TailMoments

/- If either of two new rows loses too many endpoints, it consumes part
   of the five-pair tail bound. The displayed constants are rounded out. -/
noncomputable section

namespace PairTails.Match

open Finset Real

/-- A tail bound for a set of forbidden differences on ten rows.
    W consists of the possible internal differences of the new row.
    D(x) is the subset also realized on the ten old rows at assignment x. -/
theorem reserve {X : Type*} [Fintype X] (w : Club → X → ℝ)
    (hw : ∀ i x, 0 ≤ w i x) (R : Club → X → Bool → ℤ)
    (W : Finset ℤ) (hs : ∀ z ∈ W, -z ∈ W)
    (D : (Club → X) → Finset ℤ)
    (hd : ∀ x, D x ⊆ W) (hz : ∀ x, 0 ∉ D x)
    (hb : ∀ x, ∀ z ∈ D x, ∃ i j a b, z = R i (x i) a - R j (x j) b)
    {p : ℝ} (hp : ∀ e ∈ pairs, (∑ y, pairWeight w (localScore W R) e y) ≤ p) :
    13/72 * ∑ x ∈ univ.filter (fun x ↦ 321 ≤ (D x).card), weight w x ≤ p^5 := by
  refine tail _ _ (localScore W R) hw (fun e _ ↦ range W R e) hp ?_
  intro x hx
  have ht := (mem_filter.mp hx).2
  have h : 321 ≤ (internal R x ∪ pairs.biUnion (both W R x)).card :=
    le_trans ht (card_le_card (restrict W hs R x (D x) (hd x) (hz x) (hb x)))
  have hc : (321:ℝ) ≤ ((internal R x ∪ pairs.biUnion (both W R x)).card : ℝ) := by
    exact_mod_cast h
  linarith only [hc,budget W R x]

/-- A fixed set of at most h differences, using the squared excess cap.
    The function y absorbs translations or a sign reversal. -/
theorem mass (S T : Finset ℤ) {y : ℤ → ℤ} (hy : Function.Injective y)
    (B : ℤ → ℝ) (hT : ∀ z ∉ T, B z = 0)
    (hV : (∑ t ∈ T, leak 155 (B t)^2) ≤ 714 * 742)
    {h : ℝ} (hh : (S.card : ℝ) ≤ h) :
    (∑ z ∈ S, B (y z)) ≤ 155*h + √((714*742)*h) := by
  have hA : (∑ _ ∈ S, (1:ℝ)) ≤ h := by simpa using hh
  have he := peak S T hy.injOn B hT (by norm_num) (by norm_num) hV
    (fun _ ↦ 1) (fun _ _ ↦ by norm_num) hA (H := 1) (by norm_num) (fun _ _ ↦ le_rfl)
  simpa using he

theorem cut {M d : ℕ} (hm : 714 ≤ M) (hd : d ≤ 380) (hb : 320*M < 714*d) :
    M < 850 ∧ 321 ≤ d := by omega

theorem red :
    (155*850 + √((714*742)*850))/10^6/((696:ℝ)/714)^2 ≤ 161/1000 := by
  have h : √((714*742)*850) ≤ 21222 := Real.sqrt_le_iff.mpr (by norm_num)
  repeat rw [div_le_iff₀ (by norm_num)]
  exact le_trans (add_le_add le_rfl h) (by norm_num)

theorem blue :
    (155*380 + √((714*742)*380))/(10:ℝ)^6 ≤ 731/10000 := by
  have h : √((714*742)*380) ≤ 14190 := Real.sqrt_le_iff.mpr (by norm_num)
  repeat rw [div_le_iff₀ (by norm_num)]
  exact le_trans (add_le_add le_rfl h) (by norm_num)

theorem retained {g x y : ℝ} (hg : 3217/10^6 ≤ g)
    (hx : 13/72*x ≤ (161/1000)^5) (hy : 13/72*y ≤ (161/1000)^5) :
    2/1000 ≤ g-x-y := by
  linarith only [hg,hx,hy]

theorem joint :
    (1:ℝ)/2000 ≤ (394/714)^2 - 4/714 - 4*(1972/1000-8*113/1000)/714 - 4*(731/10000) := by
  norm_num

theorem result {x y : ℝ} (hx : 2/1000 ≤ x) (hy : 1/2000 ≤ y) :
    1/10^6 ≤ x*y := by
  exact le_trans (by norm_num) (mul_le_mul hx hy (by norm_num) (by linarith only [hx]))

#print axioms reserve
#print axioms mass
#print axioms cut
#print axioms red
#print axioms blue
#print axioms retained
#print axioms joint
#print axioms result

end PairTails.Match
