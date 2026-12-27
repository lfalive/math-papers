import SkyDrawdown
import Mathlib.Order.Interval.Finset.Nat

namespace RecamanSky
open Finset

variable {u : Path} {N K h M L T a b : ℕ}

def cut (u : Path) (N h : ℕ) : ℕ :=
  Nat.findGreatest (fun i => u i ≤ h) N

theorem cut_le : cut u N h ≤ N := Nat.findGreatest_le _

theorem after_cut {i : ℕ} (hi : cut u N h < i) (he : i ≤ N) : (h:ℤ) < u i :=
  lt_of_not_ge (Nat.findGreatest_is_greatest hi he)

theorem cut_eq (P : Play u N) (he : (h:ℤ) ≤ u N) : u (cut u N h) = h := by
  have h₁ : u (cut u N h) ≤ h := Nat.findGreatest_spec (P := fun i => u i ≤ h)
    (Nat.zero_le N) (by have := P.start; omega)
  have h₂ : cut u N h ≤ N := cut_le
  rcases lt_or_eq_of_le h₂ with ht|ht
  · have := P.walk _ ht
    have := after_cut (u := u) (h := h) (N := N) (i := cut u N h+1) (by omega) ht
    omega
  · rw [ht] at h₁ ⊢
    omega

theorem guarded_cut (P : Play u N) (he : (h:ℤ) ≤ u N) (hh : 2 ≤ h)
    (hm : M ≤ cut u N h)
    (ha : ∀ i < cut u N h-M, u i + 1 < h) :
    Guard u N M (cut u N h) := by
  have hu := cut_eq P he
  refine ⟨hm,cut_le,by omega,by simpa only [hu] using ha,?_⟩
  intro i hi hi'
  rcases lt_or_eq_of_le hi with ht|rfl
  · have := after_cut ht hi'
    omega
  · exact le_rfl

def levels (u : Path) (N : ℕ) : Finset ℕ := Icc 2 (u N).toNat

theorem level_mem (hx : h ∈ levels u N) : 2 ≤ h ∧ (h:ℤ) ≤ u N := by
  rw [levels,mem_Icc] at hx
  omega

theorem cut_inj (P : Play u N) {s : Finset ℕ} (hs : s ⊆ levels u N) :
    Set.InjOn (cut u N) ↑s := by
  intro x hx y hy hxy
  have h₁ := cut_eq P (level_mem (hs hx)).2
  have h₂ := cut_eq P (level_mem (hs hy)).2
  rw [hxy] at h₁
  omega

theorem deep_count (P : Play u N) (he : R N ≤ (u N).toNat) (hk : 0 < K)
    {s : Finset ℕ} (hs : s ⊆ levels u N)
    (hd : ∀ h ∈ s, deep u K (cut u N h)) :
    s.card ≤ (dips u N K).card := by
  refine card_le_card_of_injOn (cut u N) ?_ (cut_inj P hs)
  intro h hh
  have hm := hd h hh
  refine mem_filter.mpr ⟨mem_range.mpr ?_,hm⟩
  have hn : cut u N h ≤ N := cut_le
  by_contra! hf
  have hN : cut u N h = N := by omega
  unfold deep at hm
  rw [hN] at hm
  have := level_mem (hs hh)
  have ht : top u N ≤ R N := top_le.mpr fun _ hi => (P.prefix hi).le_R hi
  omega

/-- If a moderate cut has no guard, its height is one of K+2 possible
values determined by the maximum at the beginning of its M-block. -/
theorem old_cut (P : Play u N) (hx : h ∈ levels u N) (hm : 0 < M)
    (ht : M ≤ cut u N h) (hd : ¬deep u K (cut u N h)) (hg : ¬Guard u N M (cut u N h)) :
    let y := top u ((cut u N h / M)*M)
    h ≤ y+1 ∧ y < h+K := by
  let t := cut u N h
  let r := (t/M)*M
  have hr : r ≤ t := Nat.div_mul_le_self t M
  have hr' : t < r+M := by
    have := (Nat.div_lt_iff_lt_mul hm).mp (lt_add_one (t/M))
    rw [Nat.add_mul,one_mul] at this
    exact this
  obtain ⟨hh,he⟩ := level_mem hx
  have hu : u t = h := cut_eq P he
  have hb : top u r ≤ top u t := top_mono hr
  change ¬ (u t + K ≤ (top u t : ℤ)) at hd
  change h ≤ top u r + 1 ∧ top u r < h+K
  refine ⟨?_,by omega⟩
  by_contra! hfail
  apply hg
  apply guarded_cut P he hh ht
  intro i hi
  change i < t-M at hi
  have := le_top (u := u) (n := r) (t := i) (by omega)
  omega



theorem old_count (P : Play u N) (hm : 0 < M)
    {s : Finset ℕ} (hs : s ⊆ levels u N)
    (ht : ∀ h ∈ s, M ≤ cut u N h)
    (hd : ∀ h ∈ s, ¬deep u K (cut u N h))
    (hg : ∀ h ∈ s, ¬Guard u N M (cut u N h)) :
    s.card ≤ (N/M+1)*(K+2) := by
  let f (h : ℕ) := cut u N h / M
  let g (h : ℕ) := top u (f h*M) + 1 - h
  have hbound : ∀ h ∈ s, h ≤ top u (f h*M) + 1 ∧ top u (f h*M) < h+K :=
    fun h hh => old_cut P (hs hh) hm (ht h hh) (hd h hh) (hg h hh)
  have he : s.card ≤ ((range (N/M+1)) ×ˢ (range (K+2))).card := by
    apply card_le_card_of_injOn (fun h => (f h,g h))
    · intro h hh
      have hf : f h ≤ N/M := Nat.div_le_div_right cut_le
      have := hbound h hh
      apply mem_product.mpr
      simp only [mem_range, g]
      omega
    · intro h hh j hj hxy
      have h₁ := hbound h hh
      have h₂ := hbound j hj
      simp only [Prod.mk.injEq, g] at hxy
      rw [hxy.1] at h₁
      rw [hxy.1] at hxy
      omega
  simpa using he

def modes (M : ℕ) := M * Fintype.card (Signature M)

def Twin (u : Path) (N M L T : ℕ) : Prop :=
  ∃ a b, Guard u N M a ∧ Guard u N M b ∧ a < b ∧
    M ≤ b-a ∧ b-a ≤ L ∧ signature u M a = signature u M b ∧ u a < u b ∧ b+T ≤ N

theorem gap_div {x y : ℕ} (hx : x < y)
    (he : x % M = y % M) : M ≤ y-x := by
  have h₁ := Nat.mod_add_div x M
  have h₂ := Nat.mod_add_div y M
  have h₃ : x/M < y/M := by
    by_contra! h
    have := Nat.mul_le_mul_left M h
    omega
  have h₄ := Nat.mul_le_mul_left M (show x/M+1 ≤ y/M by omega)
  rw [Nat.mul_add,mul_one] at h₄
  omega

theorem small_div {x y : ℕ} (hl : 0 < L) (he : x/L = y/L) : y-x ≤ L := by
  have h₁ := Nat.mod_add_div x L
  have h₂ := Nat.mod_add_div y L
  have h₃ := Nat.mod_lt y hl
  rw [he] at h₁
  omega

theorem early_guards_count (P : Play u N) (hm : 0 < M) (hl : 0 < L)
    {s : Finset ℕ} (hs : s ⊆ levels u N)
    (hg : ∀ h ∈ s, Guard u N M (cut u N h))
    (hearly : ∀ h ∈ s, cut u N h + T ≤ N) (hn : ¬Twin u N M L T) :
    s.card ≤ (N/L+1)*modes M := by
  let f (h : ℕ) := (cut u N h/L, cut u N h%M, signature u M (cut u N h))
  have aux : ∀ {x y}, x ∈ s → y ∈ s → f x = f y → cut u N x < cut u N y → False := by
    intro x y hx hy hxy ht
    simp only [f,Prod.mk.injEq] at hxy
    have het := after_cut ht (cut_le (u := u) (N := N) (h := y))
    have := cut_eq P (level_mem (hs hx)).2
    exact hn ⟨_,_,hg x hx,hg y hy,ht,gap_div ht hxy.2.1,
      small_div hl hxy.1,hxy.2.2,by omega,hearly y hy⟩
  have he : s.card ≤ ((range (N/L+1)) ×ˢ ((range M) ×ˢ
      (univ : Finset (Signature M)))).card := by
    apply card_le_card_of_injOn f
    · intro h _
      have ht : cut u N h/L ≤ N/L := Nat.div_le_div_right cut_le
      exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ht),mem_product.mpr
        ⟨mem_range.mpr (Nat.mod_lt _ hm),mem_univ _⟩⟩
    · intro x hx y hy hxy
      apply cut_inj P hs hx hy
      exact le_antisymm (le_of_not_gt (aux hy hx hxy.symm)) (le_of_not_gt (aux hx hy hxy))
  simpa [modes] using he



theorem guards_count (P : Play u N) (hm : 0 < M) (hl : 0 < L)
    {s : Finset ℕ} (hs : s ⊆ levels u N)
    (hg : ∀ h ∈ s, Guard u N M (cut u N h))
    (hn : ¬Twin u N M L T) :
    s.card ≤ (N/L+1)*modes M + T := by
  let e (h : ℕ) := cut u N h + T ≤ N
  have h₁ : (s.filter e).card ≤ (N/L+1)*modes M :=
    early_guards_count P hm hl ((filter_subset _ _).trans hs)
      (fun h hh => hg h (mem_filter.mp hh).1)
      (fun _ hh => (mem_filter.mp hh).2) hn
  have h₂ : (s.filter fun h => ¬ e h).card ≤ (range T).card := by
    apply card_le_card_of_injOn (fun h => N-cut u N h)
    · intro h hh
      have hm : ¬ (cut u N h + T ≤ N) := (mem_filter.mp hh).2
      have hh' : cut u N h ≤ N := cut_le
      apply mem_range.mpr
      change N-cut u N h < T
      omega
    · intro x hx y hy hxy
      change N-cut u N x = N-cut u N y at hxy
      apply cut_inj P hs (mem_filter.mp hx).1 (mem_filter.mp hy).1
      have hx' : cut u N x ≤ N := cut_le
      have hy' : cut u N y ≤ N := cut_le
      omega
  rw [card_range] at h₂
  rw [← card_filter_add_card_filter_not (s := s) e]
  exact Nat.add_le_add h₁ h₂

theorem no_twin_bound (P : Play u N) (he : R N ≤ (u N).toNat)
    (hk : 0 < K) (hm : 0 < M) (hl : 0 < L) (hn : ¬Twin u N M L T) :
    R N ≤ 2 + M + T + (dips u N K).card + (N/M+1)*(K+2) + (N/L+1)*modes M := by
  classical
  let g (h : ℕ) := Guard u N M (cut u N h)
  let e (h : ℕ) := cut u N h < M
  let f (h : ℕ) := deep u K (cut u N h)
  let X := levels u N
  let Y := X.filter fun h => ¬g h
  let Z := Y.filter fun h => ¬e h
  have hY : Y ⊆ X := filter_subset _ _
  have hZ : Z ⊆ Y := filter_subset _ _
  have hb : (X.filter g).card ≤ (N/L+1)*modes M + T :=
    guards_count P hm hl (filter_subset _ _) (fun _ hh => (mem_filter.mp hh).2) hn
  have ha : (Y.filter e).card ≤ M := by
    have h : (Y.filter e).card ≤ (range M).card := by
      apply card_le_card_of_injOn (cut u N)
      · exact fun _ hh => mem_range.mpr (mem_filter.mp hh).2
      · exact cut_inj P ((filter_subset _ _).trans hY)
    simpa using h
  have hd : (Z.filter f).card ≤ (dips u N K).card :=
    deep_count P he hk ((filter_subset _ _).trans (hZ.trans hY))
      (fun _ hh => (mem_filter.mp hh).2)
  have hc : (Z.filter fun h => ¬f h).card ≤ (N/M+1)*(K+2) := by
    refine old_count P hm ((filter_subset _ _).trans (hZ.trans hY)) ?_ ?_ ?_
    · exact fun _ hh => le_of_not_gt (mem_filter.mp (mem_filter.mp hh).1).2
    · exact fun _ hh => (mem_filter.mp hh).2
    · exact fun _ hh => (mem_filter.mp (hZ (mem_filter.mp hh).1)).2
  have h₁ : (X.filter g).card + Y.card = X.card := card_filter_add_card_filter_not g
  have h₂ : (Y.filter e).card + Z.card = Y.card := card_filter_add_card_filter_not e
  have h₃ := card_filter_add_card_filter_not (s := Z) f
  have h₄ : (u N).toNat ≤ X.card + 2 := by
    simp only [X, levels, Nat.card_Icc]
    omega
  omega

theorem block_count_bound (N b w : ℕ) :
    8*b*((N/(8*b*w)+1)*w) ≤ N+8*b*w := by
  have h := Nat.mul_div_le N (8*b*w)
  linarith only [h]

theorem repeated_guard (hp : PositiveRate) :
    ∃ M L, 0 < M ∧ 0 < L ∧ ∀ T, ∃ C, ∀ N > C, ∀ u : Path, Play u N →
      R N ≤ (u N).toNat → Twin u N M L T := by
  obtain ⟨b,hb,hr⟩ := hp
  obtain ⟨K,hk,D,hd⟩ := sparse_dips hr
  let M := 8*b*(K+2)
  let L := 8*b*modes M
  have hm : 0 < M := Nat.mul_pos (Nat.mul_pos (by decide) hb) (by omega)
  have hl : 0 < L := Nat.mul_pos (Nat.mul_pos (by decide) hb)
    (Nat.mul_pos hm Fintype.card_pos)
  refine ⟨M,L,hm,hl,fun T => ⟨8*b*(2+M+T)+D+M+L,?_⟩⟩
  intro N hn u P he
  by_contra h
  have h₁ := Nat.mul_le_mul_left (8*b) (no_twin_bound P he hk hm hl h)
  have h₂ := hd u N P he
  have h₃ : 8*b*((N/M+1)*(K+2)) ≤ N+M := block_count_bound N b (K+2)
  have h₄ : 8*b*((N/L+1)*modes M) ≤ N+L := block_count_bound N b (modes M)
  linarith only [h₁,h₂,h₃,h₄,hr N,hn,Nat.zero_le N]

#print axioms old_count
#print axioms guards_count
#print axioms repeated_guard

end RecamanSky
