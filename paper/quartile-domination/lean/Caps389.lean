import Gain389
namespace WoW389.Batch
open SimpleGraph Finset
noncomputable section
set_option maxHeartbeats 1400000

def charge (t k : ℕ) : ℝ := 4*slope t k + 3*k*rate t
def excess (q t k : ℕ) : ℝ :=
  4*((q:ℝ)-2)*slope t k + series (rate t) k 3 - 3*k*q
def Good (q t k r d : ℕ) : Prop :=
  charge t k < 3*(k:ℝ)*r ∧
  excess q t k * r < (3*(k:ℝ)*r - charge t k)*d

private theorem compare {m a r d b c e : ℝ} (hm : r ≤ m) (hr : 0 < r)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hpos : c < b*r) (h : e*r < (b*r-c)*d)
    (h' : (b*m-c)*a ≤ e*m) : a < d := by
  by_contra! ha
  have hup := mul_lt_mul_of_pos_right h (hr.trans_le hm)
  have hl := mul_le_mul_of_nonneg_right hm (mul_nonneg hc hd)
  have hs := mul_le_mul_of_nonneg_left ha
    (sub_nonneg.mpr (hpos.le.trans (mul_le_mul_of_nonneg_left hm hb)))
  have he := mul_le_mul_of_nonneg_right (hs.trans h') hr.le
  linarith only [hup,hl,he]

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
theorem cap (hn : 2 < Fintype.card V) (hf : fails G)
    {q t k r d : ℕ} (hq : quart G = q) (hq' : 2 ≤ q)
    (ht : t < 50) (hk : 0 < k) (hr : 0 < r) (g : Good q t k r d)
    (hm : r ≤ mult G) : (low G).card < d := by
  have hgamma : (mult G:ℝ)*((q:ℝ)+(low G).card) ≤ gamma G := by
    rw [← hq]
    exact_mod_cast (show mult G*(quart G + (low G).card) ≤ gamma G from hf)
  have hn' : (Fintype.card V:ℝ) ≤ 4*(((low G).card:ℝ)+((q:ℝ)-2)*mult G) := by
    have h := quart_range G hn
    rw [hq] at h
    have h' : (Fintype.card V:ℝ) ≤ 4*(((low G).card:ℝ)+((↑(q-2:ℕ)):ℝ)*mult G) := by
      exact_mod_cast h
    simpa [Nat.cast_sub hq'] using h'
  have hp := rate_mem ht.le
  have hs : 0 ≤ slope t k := by
    have h1 := sub_nonneg.mpr hp.2
    have h2 := hp.1
    unfold slope
    positivity
  have hc : 0 ≤ charge t k := by
    unfold charge
    have h2 := hp.1
    positivity
  have he := (mul_le_mul_of_nonneg_left hgamma (by positivity : 0 ≤ 3*(k:ℝ))).trans
    (estimate G ht hk)
  have hu := mul_le_mul_of_nonneg_left hn' hs
  have hf' : (3*(k:ℝ)*mult G-charge t k)*((low G).card:ℝ) ≤ excess q t k * mult G := by
    unfold charge excess
    linarith only [he,hu]
  have hfinal := compare (by exact_mod_cast hm : (r:ℝ) ≤ mult G)
    (by exact_mod_cast hr) (by positivity) hc (by positivity : 0 ≤ (d:ℝ)) g.1 g.2 hf'
  exact_mod_cast hfinal

end
end WoW389.Batch
#print axioms WoW389.Batch.cap
