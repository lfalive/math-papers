import Save389
open SimpleGraph Finset
namespace WoW389.Batch
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem nil (m t : ℕ) : schedule m t 0 0 := ⟨fun _ => 0,by simp,by simp⟩

theorem extend {m t l y z : ℕ} (hs : schedule m t l y)
    (hz : Certified (t+l+1) m z) : schedule m t (l+1) (y+z) := by
  obtain ⟨f,hf,rfl⟩ := hs
  let g := fun n => if n = l then z else f n
  have he : ∀ i ∈ range l, g i = f i := fun i hi => ite_eq_right (Nat.ne_of_lt (mem_range.mp hi))
  refine ⟨g,?_,?_⟩
  · intro i hi
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ (mem_range.mp hi)) with hi|hi
    · subst i
      simpa [g] using hz
    rw [he i (mem_range.mpr hi)]
    exact hf _ (mem_range.mpr hi)
  · rw [sum_range_succ,sum_congr rfl he,show g l = z by simp [g]]

def adjusted (t k y z : ℕ) :=
  slope t k - 3*(k:ℝ)*((z:ℝ)/1000)/50 - 2*rate t*((y:ℝ)/1000)

structure Fit (q s u t l k m y z : ℕ) : Prop where
  ok : t < 50
  endpt : t+l ≤ 50
  pos : 0 < k
  head : Certified t m y
  tail : schedule m t l z
  scale : 0 ≤ adjusted t k y z
  left : adjusted t k y z * (s:ℝ) + 100*series (rate t) k 3 < 100*3*(k:ℝ)*q
  right : adjusted t k y z * (u:ℝ) ≤ 100*3*(k:ℝ)

theorem sharpen (hc : G.Connected) (hn : 2 < Fintype.card V) (hf : fails G)
    {q s u t l k m y z : ℕ} (hq : quart G = q) (h : Fit q s u t l k m y z)
    (hm : m*mult G ≤ Fintype.card V) :
    s*mult G + u*(low G).card < 100*Fintype.card V := by
  have hx : (2:ℝ) ≤ mult G := by exact_mod_cast mult_ge G hc hn
  have hg : (mult G:ℝ) * ((q:ℝ)+(low G).card) ≤ gamma G := by
    rw [← hq]
    exact_mod_cast (show mult G*(quart G + (low G).card) ≤ gamma G from hf)
  have hm' : 0 < (mult G:ℝ) := by linarith
  have hH := mul_le_mul_of_nonneg_left (from_cert G hm h.head) (rate_mem h.ok.le).1
  have hT := mul_le_mul_of_nonneg_left (pay_schedule G hm h.tail) (by positivity : 0 ≤ 3*(k:ℝ))
  have hg' := mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ 3*(k:ℝ))
  have hb : 3*(k:ℝ)*((mult G:ℝ)*((q:ℝ)+(low G).card)) ≤
      adjusted t k y z * Fintype.card V + 3*(k:ℝ)*(low G).card +
      (mult G:ℝ)*series (rate t) k 3 := by
    unfold adjusted
    linarith only [hH,hT,hg',saved G t l k h.ok h.endpt h.pos]
  by_contra! he
  have he' : 100*(Fintype.card V:ℝ) ≤ (s:ℝ)*mult G + (u:ℝ)*(low G).card := by
    exact_mod_cast he
  have h₁ := mul_le_mul_of_nonneg_left he' h.scale
  have h₂ := mul_lt_mul_of_pos_right h.left hm'
  have h₃ := mul_le_mul_of_nonneg_right h.right (by positivity : 0 ≤ ((low G).card:ℝ))
  have h₄ := mul_le_mul_of_nonneg_right hx
    (by positivity : 0 ≤ 100*3*(k:ℝ)*(low G).card)
  linarith only [hb,h₁,h₂,h₃,h₄]
end
end WoW389.Batch
#print axioms WoW389.Batch.sharpen
