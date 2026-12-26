import Spare389
open SimpleGraph Finset
namespace WoW389.Batch
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def dropSize (i : ℕ) (x : World V) :=
  if h : i < 50 then (shed G ⟨i,h⟩ x).card else 0
def totalDrop (t l : ℕ) (x : World V) := ∑ i ∈ range l, dropSize G (t+i) x

theorem sweep (t l : ℕ) (hl : t+l ≤ 50) (x : World V) :
    ∃ R, Trim G (seed t x) R ∅ ∧ seed (t+l) x ⊆ R ∧
      R.card + totalDrop G t l x = (seed t x).card := by
  induction l with
  | zero =>
    refine ⟨seed t x,⟨Subset.rfl,empty_subset _,fun _ _ h => h,
      fun _ h => (mem_filter.mp (mem_sdiff.mp h).1).2.2.1.ge⟩,Subset.rfl,?_⟩
    simp [totalDrop]
  | succ l ih =>
    have hh : t+l < 50 := by omega
    let a : Tag := ⟨t+l,hh⟩
    obtain ⟨R,hR,hs,hc⟩ := ih hh.le
    have he := shed_subset G a x hs
    refine ⟨R \ shed G a x,⟨sdiff_subset.trans hR.sub,empty_subset _,?_,?_⟩,
      seed_rest G a x hs,?_⟩
    · intro v hv h
      exact protects G a x hs v hv (hR.safe v hv h)
    · intro v hv
      have h := (mem_filter.mp (mem_sdiff.mp hv).1).2
      exact keeps_one G a x hs h.1 (hR.keep v hv) (fun he => h.2.2 (hR.sub he))
    · rw [card_sdiff_of_subset he,totalDrop,sum_range_succ,dropSize,dite_eq_left hh]
      change R.card - (shed G a x).card + (totalDrop G t l x + (shed G a x).card) = _
      have := card_le_card he
      omega

theorem drop_pay (t l : ℕ) (hl : t+l ≤ 50) :
    (∑ i ∈ range l, (∑ u, score G (t+i+1) u)) /50 ≤
      avg (fun x => ((totalDrop G t l x):ℝ)) := by
  simp only [totalDrop,Nat.cast_sum]
  rw [avg_sum (range l) (fun i x => (dropSize G (t+i) x:ℝ)),div_eq_mul_inv,sum_mul]
  refine sum_le_sum fun i hi => ?_
  have hh := mem_range.mp hi
  have he : t+i < 50 := by omega
  simp only [dropSize,dite_eq_left he]
  rw [← div_eq_mul_inv]
  exact avg_shed G ⟨t+i,he⟩

theorem sweep_cost (t l k : ℕ) (hl : t+l ≤ 50) (hk : 0 < k) (x : World V) :
    3*(k:ℝ)*gamma G + 3*(k:ℝ)*(totalDrop G t l x) + 2*(spare G t x).card ≤
      (3*(k:ℝ)-2)*(seed t x).card + 2*(Fintype.card V:ℝ) +
       3*(k:ℝ)*(low G).card + ∑ v, bill G k (seed t x) v := by
  obtain ⟨R,tr,_,hr⟩ := sweep G t l hl x
  have ha := tr.patch hk
  rw [sum_empty,mul_zero,add_zero] at ha
  rw [bill_total]
  let S := seed (V := V) t x
  have he : 3*(k:ℝ)*gamma G + 2*(((zeroRows G S).card:ℝ) +
      ((∑ v ∈ oneRows G S, min k (G.degree v):ℕ):ℝ)) ≤
      3*(k:ℝ)*((R.card:ℝ) + (low G \ R).card + (zeroRows G S).card + (oneRows G S).card) +
      2*(pool G S).card := by exact_mod_cast ha
  have h1 : ((pool G S).card:ℝ)+(spare G t x).card+S.card ≤ Fintype.card V :=
    by exact_mod_cast free_count G t x
  have h2 : (R.card:ℝ) + totalDrop G t l x = S.card := by exact_mod_cast hr
  have h3 : ((low G \ R).card:ℝ) ≤ (low G).card := by
    exact_mod_cast (card_le_card (show low G \ R ⊆ low G from sdiff_subset))
  have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 3*(k:ℝ))
  have h5 := congrArg (fun y => 3*(k:ℝ)*y) h2
  dsimp only [S] at *
  linarith only [he,h1,h4,h5]

end
end WoW389.Batch
