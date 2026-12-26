import Patch389
import Global389
open SimpleGraph Finset
namespace WoW389.Batch
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def bill (k : ℕ) (S : Finset V) (v : V) : ℝ :=
  (3*(k:ℝ)-2)*ind (v ∈ zeroRows G S) +
  (3*(k:ℝ)-2*(min k (G.degree v):ℕ))*ind (v ∈ oneRows G S)

theorem bill_total (k : ℕ) (S : Finset V) :
    ∑ v, bill G k S v =
      (3*(k:ℝ)-2)*(zeroRows G S).card + 3*(k:ℝ)*(oneRows G S).card -
          2*((∑ v ∈ oneRows G S, min k (G.degree v):ℕ):ℝ) := by
  have h : ∀ A : Finset V, ∀ f : V → ℝ, ∑ v, f v * ind (v ∈ A) = ∑ v ∈ A, f v := by
    intro A f
    simp only [ind,mul_ite,mul_one,mul_zero,← sum_filter,filter_mem_eq_inter,univ_inter]
  rw [show (∑ v, bill G k S v) =
    (∑ v, (3*(k:ℝ)-2)*ind (v ∈ zeroRows G S)) +
    ∑ v, (3*(k:ℝ)-2*(min k (G.degree v):ℕ))*ind (v ∈ oneRows G S)
    from sum_add_distrib]
  rw [h _ (fun _ => 3*(k:ℝ)-2),h _ (fun v => 3*(k:ℝ)-2*(min k (G.degree v):ℕ)),
    sum_const,sum_sub_distrib,sum_const,nsmul_eq_mul,nsmul_eq_mul,← mul_sum,Nat.cast_sum]
  ring

theorem pool_sub (S : Finset V) : pool G S ⊆ Sᶜ := by
  intro v hv
  rcases mem_union.mp hv with h|h
  · exact mem_compl.mpr (mem_filter.mp h).2.2.2
  obtain ⟨x,hx,h⟩ := mem_biUnion.mp h
  rcases mem_insert.mp h with rfl|h
  · exact mem_compl.mpr (mem_filter.mp hx).2.2.2
  · exact mem_compl.mpr (mem_sdiff.mp h).2

theorem cost (S : Finset V) {k : ℕ} (hk : 0 < k) :
    3*(k:ℝ)*gamma G ≤
      (3*(k:ℝ)-2)*S.card + 2*(Fintype.card V:ℝ) +
       3*(k:ℝ)*(low G \ S).card + ∑ v, bill G k S v := by
  have tr : Trim G S S ∅ := ⟨Subset.rfl,empty_subset _,fun _ _ h => h,
    fun _ h => (mem_filter.mp (mem_sdiff.mp h).1).2.2.1.ge⟩
  have ha := tr.patch hk
  rw [sum_empty,mul_zero,add_zero] at ha
  have hb := card_le_card (pool_sub G S)
  have hc := card_compl_add_card S
  rw [bill_total]
  have hd : (pool G S).card + S.card ≤ Fintype.card V := by omega
  have hd' : ((pool G S).card:ℝ) + S.card ≤ Fintype.card V := by exact_mod_cast hd
  have he : 3*(k:ℝ)*gamma G + 2*(((zeroRows G S).card:ℝ) +
      ((∑ v ∈ oneRows G S, min k (G.degree v):ℕ):ℝ)) ≤
      3*(k:ℝ)*((S.card:ℝ) + (low G \ S).card + (zeroRows G S).card + (oneRows G S).card) +
      2*(pool G S).card := by exact_mod_cast ha
  linarith only [he,hd']

theorem avg_scale (c : ℝ) (f : World V → ℝ) :
    avg (fun x => c*f x) = c*avg f := by
  rw [avg,avg,← mul_sum,mul_div_assoc]

theorem low_bill (t : ℕ) (ht : t ≤ 50) :
    avg (fun x => ((low G \ seed t x).card:ℝ)) = (low G).card*rate t := by
  have e : ∀ x, low G \ seed t x = (low G).filter fun v => (x v).val < t := by
    intro x
    ext y
    simp [seed]
  simp_rw [e,← ind_sum]
  rw [avg_sum (low G) (fun v x => ind ((x v).val < t))]
  have h : ∀ v, avg (fun x : World V => ind ((x v).val < t)) = rate t := by
    intro v
    simpa only [mul_one,avg_const] using avg_below v t ht (fun _ => 1) (fun _ _ => rfl)
  simp_rw [h]
  rw [sum_const,nsmul_eq_mul]

end
end WoW389.Batch
