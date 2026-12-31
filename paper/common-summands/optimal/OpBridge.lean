import OpLoad
import OpClamp

/-! Energy in terms of the kernel model, the cumulative profile and the loading error. -/
namespace OptimalShift
open Finset
noncomputable section

variable {n m N k : ℕ} {w f : ℕ → ℝ} {B S : Finset ℕ} {X J : ℕ → ℕ → ℝ} {c D V E : ℝ}

def penalty (n : ℕ) (w f : ℕ → ℝ) (c : ℝ) :=
  2*c*(∑ i ∈ range n, (bias w i - response n f c i)^2)

def base (n : ℕ) (f : ℕ → ℝ) (c : ℝ) :=
  corner n (kernel f) - ∑ i ∈ range n, (drift n (kernel f) i)^2/(8*c)

def errorTable (B : Finset ℕ) (X : ℕ → ℕ → ℝ) (a i : ℕ) := mark B a i - X a i

theorem quad_sub (n : ℕ) (w : ℕ → ℝ) (A B : ℕ → ℕ → ℝ) :
    quad n w (fun a b => A a b - B a b) = quad n w A - quad n w B := by
  simp only [quad,mul_sub,sum_sub_distrib]

theorem decompose (hs : S ⊆ range (n+1)) (hne : S.Nonempty)
    (h : ∀ b ∈ B, b+n ≤ m) (hc : 0 < c)
    (hd : ∀ a ≤ n, ∀ i ≤ m, |cdf (errorTable B X a) i| ≤ D)
    (hv : ∀ a ≤ n, var m (X a) ≤ V)
    (hj : ∀ a ≤ n, ∀ b ≤ n, |gram m X X a b - kernel f a b - J a b| ≤ E) :
    |(1/(S.card:ℝ))^2 * (price B S + (S.card:ℝ)*B.card) -
      (base n f c + penalty n (law S) f c + residual n (law S) f c +
       quad n (law S) J + value n m (law S) (errorTable B X))| ≤ 2*D*V+E := by
  have hw := law_prob hs hne
  have ha := finite_comparison hs hne h hd hv
  have hb := quad_bound hw (A := fun a b => gram m X X a b - kernel f a b - J a b) hj
  rw [quad_sub n _ (fun a b => gram m X X a b - kernel f a b) J,quad_sub] at hb
  have he : quad n (law S) (kernel f) =
      base n f c + penalty n (law S) f c + residual n (law S) f c :=
    exact_response hw.2 f hc
  rw [← he]
  rw [abs_le] at ha hb ⊢
  unfold errorTable
  constructor <;> linarith only [ha.1,ha.2,hb.1,hb.2]

theorem price_stability (hs : S ⊆ range (n+1)) (hne : S.Nonempty)
    (h : ∀ b ∈ B, b+n ≤ m) (hc : 0 < c)
    (hd : ∀ a ≤ n, ∀ i ≤ m, |cdf (errorTable B X a) i| ≤ D)
    (hv : ∀ a ≤ n, var m (X a) ≤ V)
    (hj : ∀ a ≤ n, ∀ b ≤ n, |gram m X X a b - kernel f a b - J a b| ≤ E)
    (hk : k < N) (hn : n ≤ N) (hdp : ∀ a < N, drop f (N-1-a) = drop f a)
    (down : ∀ i < k, drop f (i+1) ≤ drop f i)
    (up : ∀ i, k ≤ i → i < N-1 → drop f i ≤ drop f (i+1)) (hf : c ≤ drop f k) :
    base n f c + penalty n (law S) f c + quad n (law S) J +
      value n m (law S) (errorTable B X) ≤
      (1/(S.card:ℝ))^2 * (price B S + (S.card:ℝ)*B.card) + (2*D*V+E) := by
  have hh := (abs_le.mp (decompose hs hne h hc hd hv hj)).1
  linarith only [hh,no_deficit (law S) hk hn hdp down up hf]

end
end OptimalShift

#print axioms OptimalShift.quad_sub
#print axioms OptimalShift.decompose
#print axioms OptimalShift.price_stability
