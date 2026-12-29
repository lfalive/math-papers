import SlidingAnchor

/-! Stitching checked blocks. The boundary value is the next 48 endpoints. -/
namespace PrimePairSieve.Sparse.Sliding

def piece (lo n head tail : ℕ) : Prop :=
  ∃ f : ℕ → ℕ,
    (∀ i < 48, f i = digit 22 head i) ∧
    (∀ i < 48, f (2*n+i) = digit 22 tail i) ∧
    (∀ j < n, pairAt (lo+j) (f (2*j)) (f (2*j+1))) ∧
    (∀ i < 2*n, anchored f i)

def leftEnd (z : ℕ) : ℕ := z &&& tile 22 48 (base 22-1)
def rightEnd (n z : ℕ) : ℕ := z >>> (22*(2*n))

variable {lo n m head mid tail z : ℕ}

theorem piece_check (hr : rowCheck lo (n+24) z = true)
    (ha : anchorCheck n z = true) (hl : leftEnd z = head) (ht : rightEnd n z = tail) :
    piece lo n head tail := by
  refine ⟨digit 22 z, ?_, ?_, fun j hj => rowCheck_sound hr (by omega),
    fun _ hi => anchorCheck_sound hr ha hi⟩
  · intro i hi
    rw [← hl,leftEnd,digit_and,digit_tile (by decide : 0 < 22)
      (by decide : base 22-1 < base 22) hi,base,Nat.and_two_pow_sub_one_eq_mod]
    exact (Nat.mod_mod _ _).symm
  · intro i _
    rw [← ht,rightEnd,digit_drop]

theorem piece_append (h1 : piece lo n head mid) (h2 : piece (lo+n) m mid tail) :
    piece lo (n+m) head tail := by
  obtain ⟨f,fl,fr,fp,fa⟩ := h1
  obtain ⟨g,gl,gr,gp,ga⟩ := h2
  let k (i : ℕ) := if i < 2*n then f i else g (i-2*n)
  have kl (i : ℕ) (hi : i < 2*n+48) : k i = f i := by
    dsimp [k]
    split
    · rfl
    · have hf := fr (i-2*n) (by omega)
      rw [show 2*n+(i-2*n) = i from by omega] at hf
      exact (gl _ (by omega)).trans hf.symm
  have kr (i : ℕ) (hi : 2*n ≤ i) : k i = g (i-2*n) := by simp [k,hi]
  refine ⟨k,?_,?_,?_,?_⟩
  · intro i hi
    rw [kl _ (by omega),fl i hi]
  · intro i hi
    rw [kr _ (by omega), show 2*(n+m)+i-2*n = 2*m+i from by omega,gr i hi]
  · intro j hj
    by_cases h : j < n
    · rw [kl _ (by omega),kl _ (by omega)]
      exact fp _ h
    · rw [kr _ (by omega),kr _ (by omega)]
      have p := gp (j-n) (by omega)
      rw [show lo+n+(j-n) = lo+j from by omega,show 2*(j-n) = 2*j-2*n from by omega,
        show 2*j-2*n+1 = 2*j+1-2*n from by omega] at p
      exact p
  · intro i hi a b c h0 h1 h2 h3 h4 h5
    by_cases h : i < 2*n
    · rw [kl _ (by omega),kl _ (by omega),kl _ (by omega),kl _ (by omega)]
      exact fa i h a b c h0 h1 h2 h3 h4 h5
    · rw [kr _ (by omega),kr _ (by omega),kr _ (by omega),kr _ (by omega)]
      apply ga (i-2*n) (by omega)
      all_goals omega

def inWindow (endAt t a : ℕ) : Prop := t ≤ a ∧ a < t+48 ∧ a < endAt

def jointAt (f : ℕ → ℕ) (endAt t : ℕ) : Prop :=
  ∀ a b c d : ℕ, inWindow endAt t a → inWindow endAt t b →
    inWindow endAt t c → inWindow endAt t d →
    f a + f b = f c + f d → (a=c ∧ b=d) ∨ (a=d ∧ b=c)

theorem from_anchor (f : ℕ → ℕ) (lo endAt : ℕ)
    (h : ∀ i, lo ≤ i → i < endAt → anchored f i) (t : ℕ) (ht : lo ≤ t) :
    jointAt f endAt t := by
  have inj (a b : ℕ) (ha : inWindow endAt t a) (hb : inWindow endAt t b)
      (he : f a = f b) : a=b := by
    unfold inWindow at *
    rcases lt_trichotomy a b with h1|h1|h1
    · exact False.elim (h a (by omega) (by omega) a b b le_rfl h1 h1
        (by omega) (by omega) (by omega) (by rw [he]))
    · exact h1
    · exact False.elim (h b (by omega) (by omega) b a a le_rfl h1 h1
        (by omega) (by omega) (by omega) (by rw [he]))
  have ordered (a b c d : ℕ) (ha : inWindow endAt t a) (hb : inWindow endAt t b)
      (hc : inWindow endAt t c) (hd : inWindow endAt t d) (hab : a ≤ b)
      (hcd : c ≤ d) (he : f a + f b = f c + f d) : a=c ∧ b=d := by
    have hac : a=c := by
      unfold inWindow at *
      rcases lt_trichotomy a c with h1|h1|h1
      · exact False.elim (h a (by omega) (by omega) b c d hab h1
          (by omega) (by omega) (by omega) (by omega) he)
      · exact h1
      · exact False.elim (h c (by omega) (by omega) d a b hcd h1
          (by omega) (by omega) (by omega) (by omega) he.symm)
    exact ⟨hac,inj b d hb hd (by rw [hac] at he; omega)⟩
  intro a b c d ha hb hc hd he
  rcases le_total a b with hab|hba <;> rcases le_total c d with hcd|hdc
  · exact Or.inl (ordered a b c d ha hb hc hd hab hcd he)
  · exact Or.inr (ordered a b d c ha hb hd hc hab hdc (by omega))
  · exact Or.inr (ordered b a c d hb ha hc hd hba hcd (by omega)).symm
  · exact Or.inl (ordered b a d c hb ha hd hc hba hdc (by omega)).symm

structure Uniform (lo hi : ℕ) (f : ℕ → ℕ) : Prop where
  pairs : ∀ t, lo ≤ t → t < hi → pairAt t (f (2*t)) (f (2*t+1))
  sums : ∀ i, 2*lo ≤ i → jointAt f (2*hi) i

theorem piece_uniform (hp : piece lo n head tail) : ∃ f, Uniform lo (lo+n) f := by
  obtain ⟨f,_,_,pairs,rows⟩ := hp
  let g (i : ℕ) := f (i-2*lo)
  refine ⟨g,?_,?_⟩
  · intro t ht hu
    dsimp [g]
    have p := pairs (t-lo) (by omega)
    rw [show lo+(t-lo) = t from by omega,show 2*(t-lo) = 2*t-2*lo from by omega,
      show 2*t-2*lo+1 = 2*t+1-2*lo from by omega] at p
    exact p
  · apply from_anchor g (2*lo) (2*(lo+n))
    intro i hi hu a b c h0 h1 h2 h3 h4 h5
    dsimp [g]
    apply rows (i-2*lo) (by omega)
    all_goals omega

#print axioms rowCheck_sound
#print axioms anchorCheck_sound
#print axioms piece_check
#print axioms piece_append
#print axioms piece_uniform

end PrimePairSieve.Sparse.Sliding
