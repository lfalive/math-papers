import MHit
import MMean

open Finset Real Filter CoverBound PrimePairSieve PrimePairSieve.Banks
  PrimePairSieve.PrimeBank PrimePairSieve.Critical
open scoped Topology
noncomputable section
namespace Pool

def weight (d : ℕ) (S : Finset ℕ) : ℝ := S.card * (1/(d:ℝ))
def rate (d : ℕ) (S : Finset ℕ) : ℝ :=
  (compatible d S 1).card * (d.totient:ℝ)⁻¹ / weight d S
def term (d : ℕ) (S : Finset ℕ) (K : ℝ) := weight d S * Real.exp (-K*rate d S)

variable {P : ℕ → Finset ℕ} {k : ℕ → ℕ} {K a : ℝ} {S : Finset ℕ} {d : ℕ}

structure Sequence (P : ℕ → Finset ℕ) (k : ℕ → ℕ) (K : ℝ) : Prop where
  big : Tendsto (fun x : ℕ => ((P x).card:ℝ) / log x) atTop atTop
  primes : ∀ᶠ X in atTop, ∀ p ∈ P X, Nat.Prime p ∧ p ≤ X
  cap : ∀ᶠ X in atTop, (k X:ℝ) ≤ K * log X

lemma Sequence.slack (H : Sequence P k K) :
    ∀ᶠ X : ℕ in atTop, K * log X < ((P X).card:ℝ) := by
  filter_upwards [H.big.eventually (eventually_gt_atTop K),eventually_ge_atTop 2] with X hh hx
  exact (lt_div_iff₀ (Real.log_pos (by exact_mod_cast hx : (1:ℝ)<X))).mp hh

lemma Sequence.enough (H : Sequence P k K) :
    ∀ᶠ X : ℕ in atTop, k X < (P X).card := by
  filter_upwards [H.cap,H.slack] with X hi hj
  exact_mod_cast lt_of_le_of_lt hi hj

lemma Sequence.growth (H : Sequence P k K) :
    Tendsto (fun x : ℕ => ((P x).card:ℝ)) atTop atTop := by
  refine tendsto_atTop_mono' _ ?_ H.big
  filter_upwards [logX.eventually (eventually_ge_atTop 1)] with X hx
  exact div_le_self (by positivity) hx

lemma Shell.weight_pos (h : Shell d S) : 0 < weight d S :=
  mul_pos (by exact_mod_cast card_pos.mpr h.nonempty) (one_div_pos.mpr (Nat.cast_pos.mpr h.pos))

lemma Shell.rate_nn (h : Shell d S) : 0 ≤ rate d S :=
  div_nonneg (by positivity) h.weight_pos.le

lemma Shell.buffer (h : Shell d S) (ha : rate d S < a) :
    ∃ δ : ℝ, 0 < δ ∧ (compatible d S 1).card * ((d.totient:ℝ)⁻¹+δ) < a * weight d S := by
  let c : ℝ := (compatible d S 1).card
  have hc : 0 ≤ c := by unfold c; positivity
  have ht : c * (d.totient:ℝ)⁻¹ < a * weight d S := (div_lt_iff₀ h.weight_pos).mp ha
  let δ := (a * weight d S - c * (d.totient:ℝ)⁻¹)/(c+1)
  have hδ : 0 < δ := div_pos (sub_pos.mpr ht) (by positivity)
  have he : δ*(c+1) = a * weight d S - c * (d.totient:ℝ)⁻¹ := div_mul_cancel₀ _ (by positivity)
  exact ⟨δ,hδ,by change c * _ < _; linarith only [he,hδ]⟩

lemma Sequence.margin (H : Sequence P k K) {c : ℝ} (hc : c < a * weight d S) :
    ∀ᶠ X : ℕ in atTop,
      (c + 6*d/((P X).card:ℝ)) * (1+a/log X) ≤
      a * (1-K*log X/((P X).card:ℝ)) * S.card * (1/d - 1/(X:ℝ)) := by
  have hl : Tendsto (fun X : ℕ => (c + 6*d/((P X).card:ℝ)) * (1+a/log X))
      atTop (𝓝 ((c+0)*(1+0))) :=
    (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop H.growth)).mul
      (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop logX))
  have hm : Tendsto (fun X : ℕ => K*log X/((P X).card:ℝ)) atTop (𝓝 0) := by
    simpa only [div_div_eq_mul_div] using
      (tendsto_const_nhds (x:=K)).div_atTop H.big
  have hr : Tendsto (fun X : ℕ => a * (1-K*log X/((P X).card:ℝ)) * S.card *
       (1/d - 1/(X:ℝ))) atTop (𝓝 (a*(1-0)*S.card*(1/(d:ℝ)-0))) :=
    ((tendsto_const_nhds.mul (tendsto_const_nhds.sub hm)).mul tendsto_const_nhds).mul
      (tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop))
  exact (hl.eventually_lt hr (by unfold weight at hc; linarith)).mono (fun _ hh => hh.le)

lemma block_score (H : Sequence P k K) (h : Shell d S) (ha : rate d S < a) :
    ∀ᶠ X : ℕ in atTop, (rows X d S).card * exp (-K*a) ≤
      ∑ n ∈ rows X d S, survival (shifts X) (P X) (k X) n ^ k X := by
  obtain ⟨δ,hδ,hc⟩ := h.buffer ha
  filter_upwards [H.margin hc,H.primes,H.cap,H.slack,H.enough,
    column_bound h.pos hδ,count_large,eventually_ge_atTop d,eventually_ge_atTop 2]
    with X hh hp hs hk he hw hc' hx hx'
  have hL : 0 < Real.log X := Real.log_pos (by exact_mod_cast hx')
  have ha' := h.rate_nn.trans ha.le
  apply start (shifts X) he ha' hL hs
  exact comparison hL (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega)) ha'
    (Nat.cast_pos.mpr h.pos) hs hk.le (h.size X) (Nat.cast_nonneg _)
    (hits h hx hc' hp hδ hw) hh

end Pool
