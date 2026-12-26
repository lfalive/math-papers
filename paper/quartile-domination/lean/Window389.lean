import Certified389
import Steps389

/-! The 57 finite prices are checked in Steps389. Accumulate them in
label order before passing from integer units to the graph bound. -/
open Finset
namespace WoW389.Grid
noncomputable section

def Window (n s : ℕ) : Prop :=
  ∃ p : ℕ → ℝ, p 574 = frac 184881682328 ∧
    (∑ i ∈ Ico 574 (574+n), p (i+1)) = frac s ∧
    ∀ t ∈ Icc 574 (574+n), Price t (p t)

theorem start : Window 0 0 := by
  refine ⟨fun _ => frac 184881682328,rfl,?_,?_⟩
  · simp [frac]
  · intro t ht
    have he : t = 574 := by rw [mem_Icc] at ht; omega
    subst t
    exact verify_price (by decide) verify574

theorem append {n s A b : ℕ} {W : List Ticket}
    (h : Window n s) (ht : 574+n+1 ≤ 630)
    (he : Verify (574+n+1) A b W) : Window (n+1) (s+A) := by
  obtain ⟨p,hp,hs,hv⟩ := h
  let q := fun t => if t = 574+n+1 then frac A else p t
  have prev : ∀ i ∈ Ico 574 (574+n), q (i+1) = p (i+1) := by
    intro i hi
    rw [mem_Ico] at hi
    exact ite_eq_right (by omega)
  refine ⟨q,?_,?_,?_⟩
  · exact (ite_eq_right (by omega : 574 ≠ 574+n+1)).trans hp
  · rw [← Nat.add_assoc,sum_Ico_succ_top (by omega : 574 ≤ 574+n),sum_congr rfl prev,hs,
        show q (574+n+1) = frac A by simp [q]]
    unfold frac
    rw [Nat.cast_add,add_div]
  · intro t ht'
    unfold q
    split
    next heq =>
      subst t
      exact verify_price ht he
    next hn =>
      rw [mem_Icc] at ht'
      exact hv t (mem_Icc.mpr ⟨ht'.1,by omega⟩)

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

theorem complete : Window 56 3479162978176 := by
  have h0 := start
  have h1 := append h0 (by decide) verify575
  have h2 := append h1 (by decide) verify576
  have h3 := append h2 (by decide) verify577
  have h4 := append h3 (by decide) verify578
  have h5 := append h4 (by decide) verify579
  have h6 := append h5 (by decide) verify580
  have h7 := append h6 (by decide) verify581
  have h8 := append h7 (by decide) verify582
  have h9 := append h8 (by decide) verify583
  have h10 := append h9 (by decide) verify584
  have h11 := append h10 (by decide) verify585
  have h12 := append h11 (by decide) verify586
  have h13 := append h12 (by decide) verify587
  have h14 := append h13 (by decide) verify588
  have h15 := append h14 (by decide) verify589
  have h16 := append h15 (by decide) verify590
  have h17 := append h16 (by decide) verify591
  have h18 := append h17 (by decide) verify592
  have h19 := append h18 (by decide) verify593
  have h20 := append h19 (by decide) verify594
  have h21 := append h20 (by decide) verify595
  have h22 := append h21 (by decide) verify596
  have h23 := append h22 (by decide) verify597
  have h24 := append h23 (by decide) verify598
  have h25 := append h24 (by decide) verify599
  have h26 := append h25 (by decide) verify600
  have h27 := append h26 (by decide) verify601
  have h28 := append h27 (by decide) verify602
  have h29 := append h28 (by decide) verify603
  have h30 := append h29 (by decide) verify604
  have h31 := append h30 (by decide) verify605
  have h32 := append h31 (by decide) verify606
  have h33 := append h32 (by decide) verify607
  have h34 := append h33 (by decide) verify608
  have h35 := append h34 (by decide) verify609
  have h36 := append h35 (by decide) verify610
  have h37 := append h36 (by decide) verify611
  have h38 := append h37 (by decide) verify612
  have h39 := append h38 (by decide) verify613
  have h40 := append h39 (by decide) verify614
  have h41 := append h40 (by decide) verify615
  have h42 := append h41 (by decide) verify616
  have h43 := append h42 (by decide) verify617
  have h44 := append h43 (by decide) verify618
  have h45 := append h44 (by decide) verify619
  have h46 := append h45 (by decide) verify620
  have h47 := append h46 (by decide) verify621
  have h48 := append h47 (by decide) verify622
  have h49 := append h48 (by decide) verify623
  have h50 := append h49 (by decide) verify624
  have h51 := append h50 (by decide) verify625
  have h52 := append h51 (by decide) verify626
  have h53 := append h52 (by decide) verify627
  have h54 := append h53 (by decide) verify628
  have h55 := append h54 (by decide) verify629
  have h56 := append h55 (by decide) verify630
  exact h56

theorem arithmetic :
    tariff (frac 3479162978176) (frac 184881682328) < 69 * (1699782/100000:ℝ) := by
  norm_num [tariff,frac,scale,rate,Batch.series,Batch.stream,Batch.offset]

#print axioms complete
#print axioms arithmetic
end
end WoW389.Grid
